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

-- Pointwise Assouad spectrum: necessary conditions, constructions, classification.
import Fractals.Pointwise.Basic
import Fractals.Pointwise.Necessity
import Fractals.Pointwise.Dimensions
import Fractals.Pointwise.Floor
import Fractals.Pointwise.LevelSets
import Fractals.Pointwise.Generic
import Fractals.Pointwise.Euclid
import Fractals.Pointwise.Grid
import Fractals.Pointwise.Exact
import Fractals.Pointwise.Joint
import Fractals.Pointwise.Oscillation
import Fractals.Pointwise.Classification
import Fractals.Pointwise.Carpet
-- Pointwise Assouad spectrum, second part: shape of the spectra, three scales, examples.
import Fractals.Pointwise.Shape
import Fractals.Pointwise.Chain
import Fractals.Pointwise.Constant
import Fractals.Pointwise.Invisible
import Fractals.Pointwise.Comb
import Fractals.Pointwise.Typical
import Fractals.Pointwise.Cluster
import Fractals.Pointwise.MeasureSpectrum
-- Pointwise Assouad spectrum, third part: learning rate at a point, slopes, prescribed dimension.
import Fractals.Pointwise.Learning
import Fractals.Pointwise.Slopes
import Fractals.Pointwise.LocalMean
import Fractals.Pointwise.PrescribedTools
import Fractals.Pointwise.PrescribedSet
import Fractals.Pointwise.Prescribed
