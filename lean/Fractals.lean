/-
All formal proofs of the book, in the order in which they depend on each other.
`lake build` compiles this file and with it every module below.
-/

-- Takagi graphs: the count on a grid, the bound for a = 7/10, the formula, the gap.
import Fractals.Takagi
import Fractals.Slices
import Fractals.Assouad
import Fractals.Certificate
import Fractals.CertData
import Fractals.Main
import Fractals.Copies
import Fractals.LevelSet
import Fractals.AssouadLower
import Fractals.Gap
import Fractals.LevelDim
import Fractals.FormulaCover
import Fractals.Formula
import Fractals.Porous

-- Projection profiles: the necessary condition, the construction, the classification.
import Fractals.Shadows
import Fractals.Profile.Gauge
import Fractals.Profile.Cantor
import Fractals.Profile.Blocks
import Fractals.Profile.OpenSys
import Fractals.Profile.Main
import Fractals.Profile.Classification
import Fractals.Profile.Positive

-- Carpets: crossings of column pressures.
import Fractals.TenTransitions
import Fractals.ExpSums
import Fractals.TwoMap
