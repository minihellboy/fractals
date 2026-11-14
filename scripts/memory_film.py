"""Render: uv run manim -qh --fps 30 scripts/memory_film.py MemoryFilm

Uses raster layers for deep iterations, preserving exact address geometry without
animating hundreds of thousands of individual vector squares.
"""
from manim import *
from fractals.model import MemorySystem, preset, address_bounds
import numpy as np

BG = "#FAF9F6"
INK = "#242A2E"
MUTED = "#56616A"
GREEN = "#315EB4"
GOLD = "#A14C23"
RED = "#B44436"
LINE = "#D5D8D8"
COLORS = ["#A14C23", "#315EB4", "#874C89", "#287568", "#A03E53", "#88731D", "#246C84", "#6652A4"]
config.background_color = BG


def text(s, size=25, color=INK, mono=False):
    return Text(s, font="Geist Mono" if mono else "STIX Two Text", font_size=size, color=color)


def picture(system, depth=8, side=4.8, center=LEFT * 3.4):
    image = ImageMobject(system.image(depth))
    image.set_resampling_algorithm(RESAMPLING_ALGORITHMS["nearest"])
    image.height = side
    image.move_to(center)
    return image


def cell(word, center=LEFT * 3.4, side=4.8, color=GOLD, width=3):
    x, y, size = address_bounds(word)
    return Square(side_length=side * size, stroke_color=color, stroke_width=width,
                  fill_color=color, fill_opacity=.10).move_to(center + np.array([(x + size / 2 - .5) * side, (y + size / 2 - .5) * side, 0]))


class MemoryFilm(Scene):
    def chapter(self, number, title, subtitle):
        self.play(*[FadeOut(m) for m in list(self.mobjects)], run_time=.6)
        kicker = text(f"MEMORY   /   {number}", 13, GREEN, True).to_corner(UL, buff=.55)
        heading = text(title, 31).next_to(kicker, DOWN, aligned_edge=LEFT, buff=.25)
        rule = Line(LEFT * 6.55, RIGHT * 6.55, color=LINE, stroke_width=1).shift(UP * 2.55)
        caption = text(subtitle, 17, MUTED).to_edge(DOWN, buff=.43)
        self.play(FadeIn(kicker), FadeIn(heading, shift=UP*.12), Create(rule), FadeIn(caption), run_time=.8)
        return caption

    def body(self, lines, center=RIGHT*3.0, size=24):
        group = VGroup(*[text(s, size, MUTED) for s in lines]).arrange(DOWN, aligned_edge=LEFT, buff=.22)
        group.move_to(center)
        if group.width > 5.6:
            group.scale_to_fit_width(5.6)
        return group

    def construct(self):
        # Opening: the subject itself supplies the imagery.
        hero = picture(preset("one-rule"), 9, 5.0, RIGHT*3.65)
        small = text("A GEOMETRY OF FORBIDDEN THINGS", 12, GREEN, True).move_to(LEFT*3.45+UP*1.65)
        title = VGroup(text("Small rules.", 56), text("Infinite worlds.", 56, GREEN)).arrange(DOWN, aligned_edge=LEFT, buff=.1).move_to(LEFT*3.25+UP*.25)
        if title.width>6.2:title.scale_to_fit_width(6.2)
        desc = text("Four maps. A different future.", 20, MUTED).next_to(title, DOWN, aligned_edge=LEFT, buff=.45)
        self.play(FadeIn(hero, shift=LEFT*.2), FadeIn(small), run_time=1.4)
        self.play(LaggedStart(*[FadeIn(t, shift=UP*.15) for t in title], lag_ratio=.25), FadeIn(desc), run_time=1.5)
        self.wait(3)

        self.chapter("01", "An address is a place.", "Spatial addresses read from the outside in: 1, then 2, then 3.")
        full = picture(preset("full"), 3)
        labels = VGroup(*[text(str(i), 36, BG).move_to(cell(str(i)).get_center()) for i in range(1,5)])
        cross = VGroup(Line(LEFT*5.8, LEFT*1.0, color=BG),Line(LEFT*3.4+UP*2.4,LEFT*3.4+DOWN*2.4,color=BG))
        explanation = self.body(["Each symbol chooses a quadrant.", "Each next digit chooses a quadrant", "inside the previous one."])
        self.play(FadeIn(full), FadeIn(labels), Create(cross), FadeIn(explanation),run_time=1)
        self.wait(2)
        selected=VGroup()
        for n in range(1,4):
            box=cell("123"[:n]); tag=text("123"[:n],42,GOLD,True).move_to(RIGHT*2.8+DOWN*1.4)
            if n==1:self.play(Create(box),FadeIn(tag),run_time=.8)
            else:self.play(Create(box),Transform(tag_previous,tag),run_time=.8)
            selected.add(box)
            if n==1:tag_previous=tag
            self.wait(.8)
        self.wait(1.5)

        self.chapter("02", "The maps run in the opposite order.", "A new map prepends its symbol. Execution 3 → 2 → 1 produces spatial address 123.")
        faint=picture(preset("full"),3);faint.set_opacity(.25)
        explanation=self.body(["Apply the innermost map first.", "Then wrap it in the next map.", "The newest symbol goes on the left."],RIGHT*3.05+UP*.4)
        self.play(FadeIn(faint),FadeIn(explanation))
        token=text("start anywhere",20,MUTED).move_to(RIGHT*2.9+DOWN*1.2)
        self.add(token)
        outline=None
        for word,formula in [("3","T₃"),("23","T₂ ∘ T₃"),("123","T₁ ∘ T₂ ∘ T₃")]:
            target=cell(word)
            label=text(f"{formula}   →   {word}",30,GOLD,True).move_to(RIGHT*2.9+DOWN*1.2)
            animations=[Transform(token,label)]
            animations.append(Create(target) if outline is None else Transform(outline,target))
            self.play(*animations,run_time=1)
            if outline is None:outline=target
            self.wait(1.5)

        self.chapter("03", "One forbidden word. Holes at every scale.", "Spatial 41 is forbidden: T₄ may not follow T₁. Every address containing 41 is removed.")
        system=preset("one-rule")
        image=picture(preset("full"),2)
        statement=self.body(["Forbid 41.", "Keep all four maps.", "Change just one allowed transition."],RIGHT*3.0+UP*.6)
        statement[0].set_color(RED)
        self.play(FadeIn(image),FadeIn(statement))
        hole=cell("41",color=RED)
        self.play(Create(hole),run_time=.8);self.wait(1.4)
        replacement=picture(system,2)
        self.play(FadeOut(image),FadeIn(replacement),run_time=.6);image=replacement
        count_label=text("depth 2    /    15 cells",22,GREEN,True).move_to(RIGHT*2.8+DOWN*.9)
        self.play(FadeIn(count_label));self.wait(1)
        self.play(FadeOut(hole))
        for depth in range(3,9):
            replacement=picture(system,depth)
            new_count=text(f"depth {depth}    /    {system.counts(depth)[-1]:,} cells",22,GREEN,True).move_to(count_label)
            self.play(FadeOut(image),FadeIn(replacement),Transform(count_label,new_count),run_time=.6)
            image=replacement
            if depth==3:
                holes=VGroup(*[cell(w,color=RED,width=2) for w in ["141","241","341","441"]])
                self.play(Create(holes),run_time=.7);self.wait(1.3);self.play(FadeOut(holes),run_time=.4)
            self.wait(.6)
        self.wait(2)

        self.chapter("04", "Counting becomes dimension.", "The branching rate tells us how much geometry survives each doubling of magnification.")
        image=picture(system,8,4.6,LEFT*3.5+DOWN*.1)
        lines=self.body(["Allowed addresses:", "4, 15, 56, 209, 780, …", "Growth per digit: λ = 2 + √3"],RIGHT*2.8+UP*.8,size=25)
        lines[1].set_color(GREEN)
        formula=text("D = log₂ λ = 1.89997",32,GOLD).move_to(RIGHT*2.8+DOWN*.8)
        self.play(FadeIn(image),FadeIn(lines),run_time=.8);self.wait(3)
        self.play(Write(formula),run_time=1.2);self.wait(3)
        area=text("Almost a plane. Still zero area.",22,GREEN).move_to(RIGHT*2.8+DOWN*1.65)
        self.play(FadeIn(area,shift=UP*.1));self.wait(3)

        self.chapter("05", "The useful past becomes a state.", "Forbid 144. The last symbol alone cannot determine which symbol may come next.")
        image=picture(preset("long-memory"),8,4.6,LEFT*3.5+DOWN*.1)
        upper=VGroup(text("14",42,GREEN,True),text("→",32,MUTED),text("4",42,RED,True),text("forbidden",19,RED)).arrange(RIGHT,buff=.3).move_to(RIGHT*2.8+UP*.8)
        lower=VGroup(text("24",42,GREEN,True),text("→",32,MUTED),text("4",42,GREEN,True),text("allowed",19,GREEN)).arrange(RIGHT,buff=.3).move_to(RIGHT*2.8+DOWN*.2)
        note=self.body(["Both histories end in 4.","Their possible futures differ.","Remember the relevant suffix."],RIGHT*2.8+DOWN*1.5,size=20)
        self.play(FadeIn(image),FadeIn(upper),run_time=1);self.wait(2)
        self.play(FadeIn(lower),run_time=.7);self.wait(2)
        self.play(FadeIn(note),run_time=.7);self.wait(3)

        self.chapter("06", "Memory can become geometry.", "Two Romes, 1 and 4. Eight composite maps. The same attractor without an explicit memory state.")
        rome=preset("rome");image=picture(rome,8,4.8,LEFT*3.4)
        words=["1","4","21","24","31","34","321","324"]
        explanation=self.body(["A Rome accepts every previous map.","Its quadrant contains the whole world,", "scaled down by one half."],RIGHT*3.0+UP*.8,size=23)
        self.play(FadeIn(image),FadeIn(explanation),run_time=.8)
        boxes=VGroup(*[cell(word,color=COLORS[i],width=3) for i,word in enumerate(words)])
        labels=VGroup(*[text(word,17,COLORS[i],True).move_to(boxes[i]) for i,word in enumerate(words)])
        self.play(LaggedStart(*[Create(b) for b in boxes],lag_ratio=.22),LaggedStart(*[FadeIn(l) for l in labels],lag_ratio=.22),run_time=3)
        scales=self.body(["2 copies at 1/2", "4 copies at 1/4", "2 copies at 1/8"],RIGHT*2.3+DOWN*1.05,size=24)
        self.play(FadeIn(scales));self.wait(3)
        # Show the copies actually assembling into the identical set.
        pieces=Group()
        for i,word in enumerate(words):
            _,_,size=address_bounds(word)
            piece=picture(rome,8-len(word),4.8*size,boxes[i].get_center())
            pieces.add(piece)
        self.play(FadeOut(image),FadeOut(boxes),FadeOut(labels),run_time=.5)
        self.play(LaggedStart(*[FadeIn(p,shift=UP*.12) for p in pieces],lag_ratio=.2),run_time=2.8)
        self.wait(3)

        self.chapter("07", "The same maps. Entirely different worlds.", "Change the language. Change the geometry. Explore the rules in the local observatory.")
        gallery=Group();titles=VGroup();dims=VGroup()
        for i,(name,label) in enumerate([("one-rule","FORBID 41"),("no-repeat","NEVER REPEAT"),("two-lines","ALTERNATE VERTICAL BITS")]):
            center=LEFT*4.5+RIGHT*4.5*i
            sys=preset(name)
            pic=picture(sys,8,3.6,center+UP*.1)
            gallery.add(pic)
            titles.add(text(label,13,GREEN,True).move_to(center+UP*2.2))
            dims.add(text(f"D = {sys.dimension:.5f}",21,GOLD,True).move_to(center+DOWN*2.1))
        self.play(LaggedStart(*[FadeIn(p,shift=UP*.15) for p in gallery],lag_ratio=.3),FadeIn(titles),run_time=1.5)
        self.play(FadeIn(dims),run_time=.8);self.wait(4)
        self.play(*[FadeOut(m) for m in list(self.mobjects)],run_time=.8)
        end=text("A fractal is a language you can walk into.",37,GREEN)
        foot=text("MEMORY  /  THE GEOMETRY OF WHAT CANNOT HAPPEN",12,MUTED,True).next_to(end,DOWN,buff=.55)
        self.play(FadeIn(end,shift=UP*.12),FadeIn(foot),run_time=1.2);self.wait(3)
