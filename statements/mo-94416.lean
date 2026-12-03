import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weak Dirichlet heat equation on a graph

Source: https://mathoverflow.net/questions/94416/surface-pde-heat-equation-weak-form-and-existence-uniqueness

The question writes the coordinates for a surface and also specifies an n-dimensional
parameter domain. We use the n-dimensional graph over an open set. The height is C² on the
parameter domain, so its coordinate Laplace–Beltrami expression is defined classically there.
The initial datum belongs to surface L². Zero boundary values are imposed in the Dirichlet
form domain, obtained by closing the compactly supported smooth functions in the graph norm.
No boundedness, boundary regularity, or global bound on the height derivative is imposed.
-/

namespace OMA.S_mo_94416

open MeasureTheory Set
open scoped ENNReal Interval ContDiff

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def graphWeight {n : ℕ} (p : Coord n) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2)

noncomputable def graphMetric {n : ℕ} (p z : Coord n) : Coord n :=
  z + inner ℝ p z • p

noncomputable def graphStiffness {n : ℕ} (p z : Coord n) : Coord n :=
  graphWeight p • z - (inner ℝ p z / graphWeight p) • p

noncomputable def graphStiffnessSqrt {n : ℕ} (p z : Coord n) : Coord n :=
  let w := graphWeight p
  Real.sqrt w • z - (inner ℝ p z / (Real.sqrt w * (w + 1))) • p

noncomputable def surfaceMeasure {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    Measure (Coord n) :=
  (volume.restrict A).withDensity
    (fun x => ENNReal.ofReal (graphWeight (gradientWithin h A x)))

noncomputable abbrev Mass {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :=
  Lp ℝ 2 (surfaceMeasure A h)

noncomputable abbrev Energy {n : ℕ} (A : Set (Coord n)) :=
  Lp (Coord n) 2 (volume.restrict A)

def SmoothTest {n : ℕ} (A : Set (Coord n)) (φ : Coord n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ IsCompact (tsupport φ) ∧ tsupport φ ⊆ A

noncomputable def energyGradient {n : ℕ} (A : Set (Coord n)) (h φ : Coord n → ℝ)
    (x : Coord n) : Coord n :=
  graphStiffnessSqrt (gradientWithin h A x) (gradient φ x)

noncomputable def formDomain {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    Set (Mass A h × Energy A) :=
  closure {v | ∃ (φ : Coord n → ℝ), SmoothTest A φ ∧
    ∃ (hu : MemLp φ 2 (surfaceMeasure A h))
      (hv : MemLp (energyGradient A h φ) 2 (volume.restrict A)),
      v = (hu.toLp φ, hv.toLp (energyGradient A h φ))}

noncomputable def coordinateLaplace {n : ℕ} (A : Set (Coord n)) (h f : Coord n → ℝ)
    (x : Coord n) : ℝ :=
  let flux y := graphStiffness (gradientWithin h A y) (gradientWithin f A y)
  (graphWeight (gradientWithin h A x))⁻¹ *
    LinearMap.trace ℝ (Coord n) (fderivWithin ℝ flux A x).toLinearMap

def WeakHeat {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) (T : ℝ)
    (u₀ : Mass A h) (u : ℝ → Mass A h × Energy A) : Prop :=
  let tspan := Icc 0 T
  ContinuousOn (fun t => (u t).1) tspan ∧ (u 0).1 = u₀ ∧
  MemLp u 2 (volume.restrict tspan) ∧
  (∀ᵐ t ∂volume.restrict tspan, u t ∈ formDomain A h) ∧
  ∀ t ∈ tspan, ∀ v ∈ formDomain A h,
    inner ℝ (u t).1 v.1 + (∫ s in 0..t, inner ℝ (u s).2 v.2) = inner ℝ u₀ v.1

theorem main : ∀ (n : ℕ) (A : Set (Coord n)) (h : Coord n → ℝ),
    IsOpen A → ContDiffOn ℝ 2 h A →
    (∀ p z : Coord n, graphStiffness p (graphMetric p z) = graphWeight p • z) ∧
    (∀ e : Energy A, (0, e) ∈ formDomain A h → e = 0) ∧
    (∀ p z y : Coord n,
      inner ℝ (graphStiffnessSqrt p z) (graphStiffnessSqrt p y) =
        inner ℝ (graphStiffness p z) y) ∧
    (∀ (f φ : Coord n → ℝ), ContDiffOn ℝ 2 f A → SmoothTest A φ →
      (∫ x in A, -(coordinateLaplace A h f x) * φ x * graphWeight (gradientWithin h A x)) =
        ∫ x in A, inner ℝ (graphStiffness (gradientWithin h A x) (gradientWithin f A x))
          (gradient φ x)) ∧
    (∀ (T : ℝ), 0 < T → ∀ u₀ : Mass A h,
      (∃ u, WeakHeat A h T u₀ u) ∧
      ∀ u v, WeakHeat A h T u₀ u → WeakHeat A h T u₀ v →
        (∀ t ∈ Icc 0 T, (u t).1 = (v t).1) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), (u t).2 = (v t).2) := by
  sorry

end OMA.S_mo_94416
