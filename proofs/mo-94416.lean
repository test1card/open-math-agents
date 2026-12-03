import OMAStatements.S_mo_94416
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LeftRight
import Mathlib.LinearAlgebra.Complex.Module

/-! A weak Dirichlet heat equation on a smooth graph. The proof uses the closed graph of
the weighted gradient, the functional calculus of the form embedding, and the integrated
energy identity. Source: MathOverflow question 94416. -/

namespace OMA.S_mo_94416

open MeasureTheory Set
open scoped ENNReal Interval ContDiff

theorem graphStiffnessSqrt_inner {n : ℕ} (p z y : Coord n) :
    inner ℝ (graphStiffnessSqrt p z) (graphStiffnessSqrt p y) =
      inner ℝ (graphStiffness p z) y := by
  let w := graphWeight p
  have hw_sq : w ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  have hs_sq : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw.le
  have hw1 : 0 < w + 1 := by linarith
  have hp : inner ℝ p p = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
  simp only [graphStiffnessSqrt, graphStiffness, ← show w = graphWeight p from rfl, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm z p, hp]
  field_simp [hw.ne', hs.ne', hw1.ne']
  ring_nf
  have hs_four : (Real.sqrt w) ^ 4 = w ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs_sq]
  rw [hs_four, hs_sq]
  linear_combination -w * inner ℝ z p * inner ℝ p y * hw_sq



private theorem continuous_mul_compact_test {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {F v : Coord n → ℝ} (hF : ContinuousOn F A) (hv : Continuous v)
    (hvs : tsupport v ⊆ A) : Continuous (fun x => F x * v x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ A
  · exact (hF x hx).continuousAt (hA.mem_nhds hx) |>.mul hv.continuousAt
  have hxv : x ∉ tsupport v := fun h => hx (hvs h)
  have he : (fun y => F y * v y) =ᶠ[nhds x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hxv] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  exact continuousAt_const.congr he.symm

theorem integrable_mul_compact_test {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {F v : Coord n → ℝ} (hF : ContinuousOn F A) (hv : Continuous v)
    (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ A) :
    Integrable (fun x => F x * v x) := by
  exact (continuous_mul_compact_test hA hF hv hvs).integrable_of_hasCompactSupport
    (hvc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)

theorem partial_integration {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {F φ : Coord n → ℝ} (hF : ContDiffOn ℝ 1 F A) (hφ : SmoothTest A φ)
    (e : Coord n) :
    (∫ x in A, -(fderivWithin ℝ F A x e) * φ x) =
      ∫ x in A, F x * fderiv ℝ φ x e := by
  obtain ⟨hφreg, hφc, hφs⟩ := hφ
  have hφdiff : ContDiff ℝ 1 φ := hφreg.of_le (by simp)
  have hφgradcont : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφdiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφgradc : HasCompactSupport (fun x => fderiv ℝ φ x e) := (show HasCompactSupport φ from hφc).fderiv_apply ℝ e
  have hφgrads : tsupport (fun x => fderiv ℝ φ x e) ⊆ A :=
    (tsupport_fderiv_apply_subset ℝ e).trans hφs
  have hFgradcont : ContinuousOn (fun x => fderiv ℝ F x e) A :=
    (hF.continuousOn_fderiv_of_isOpen hA (by simp)).clm_apply continuousOn_const
  have hm := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := e) (integrable_mul_compact_test hA hFgradcont hφreg.continuous hφc hφs)
    (integrable_mul_compact_test hA hF.continuousOn hφgradcont hφgradc hφgrads)
    (integrable_mul_compact_test hA hF.continuousOn hφreg.continuous hφc hφs)
    (fun x hx => (hF x (hφs hx)).differentiableWithinAt (by simp)
      |>.differentiableAt (hA.mem_nhds (hφs hx)))
    (fun x _ => hφdiff.differentiable (by simp) x)
  rw [← integral_indicator hA.measurableSet, ← integral_indicator hA.measurableSet]
  have hleft : A.indicator (fun x => -(fderivWithin ℝ F A x e) * φ x) =
      fun x => -(fderiv ℝ F x e * φ x) := by
    funext x
    by_cases hx : x ∈ A
    · simp [hx, fderivWithin_of_isOpen hA hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))]
  have hright : A.indicator (fun x => F x * fderiv ℝ φ x e) =
      fun x => F x * fderiv ℝ φ x e := by
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · have hzero := image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ φ y e) (fun h => hx (hφgrads h))
      simp [hx, hzero]
  rwa [hleft, hright, integral_neg, eq_comm]



private theorem graph_flux_contDiffOn {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h f : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) (hf : ContDiffOn ℝ 2 f A) :
    ContDiffOn ℝ 1
      (fun x => graphStiffness (gradientWithin h A x) (gradientWithin f A x)) A := by
  have gradDiff (g : Coord n → ℝ) (hg : ContDiffOn ℝ 2 g A) :
      ContDiffOn ℝ 1 (gradientWithin g A) A := by
    exact (InnerProductSpace.toDual ℝ (Coord n)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn (hg.fderivWithin hA.uniqueDiffOn (by norm_num))
  have hp := gradDiff h hh
  have hz := gradDiff f hf
  have hpos (p : Coord n) : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hq : ContDiffOn ℝ 1 (fun x => 1 + ‖gradientWithin h A x‖ ^ 2) A := by
    have hOne : ContDiffOn ℝ 1 (fun _ : Coord n => (1 : ℝ)) A := contDiffOn_const
    have H := hOne.add (hp.inner ℝ hp)
    simpa only [real_inner_self_eq_norm_sq] using H
  have hw := hq.sqrt (fun x _ => (hpos _).ne')
  exact (hw.smul hz).sub (((hp.inner ℝ hz).div hw
    (fun x _ => (Real.sqrt_pos.2 (hpos _)).ne')).smul hp)

private theorem partial_trace {n : ℕ} (L : Coord n →L[ℝ] Coord n) :
    LinearMap.trace ℝ (Coord n) L.toLinearMap =
      ∑ i : Fin n, L (EuclideanSpace.basisFun (Fin n) ℝ i) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis]
  rfl

theorem coordinate_gradient_apply {n : ℕ} (φ : Coord n → ℝ) (x : Coord n) (i : Fin n) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  calc
    _ = InnerProductSpace.toDual ℝ (Coord n) (gradient φ x)
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right]
      simp
    _ = _ := congrArg (fun L : Coord n →L[ℝ] ℝ => L _) (toDual_gradient (f := φ) (x := x))



theorem graphStiffness_mul_metric {n : ℕ} (p z : Coord n) :
    graphStiffness p (graphMetric p z) = graphWeight p • z := by
  let w := graphWeight p
  have hw_sq : w ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hc : (inner ℝ p z + inner ℝ p z * ‖p‖ ^ 2) / w = w * inner ℝ p z := by
    field_simp [hw.ne']
    linear_combination -(inner ℝ p z) * hw_sq
  change w • (z + inner ℝ p z • p) -
    (inner ℝ p (z + inner ℝ p z • p) / w) • p = w • z
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc, smul_add,
    smul_smul, add_sub_cancel_right]

theorem coordinate_integration_by_parts {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h f φ : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) (hf : ContDiffOn ℝ 2 f A)
    (hφ : SmoothTest A φ) :
    (∫ x in A, -(coordinateLaplace A h f x) * φ x * graphWeight (gradientWithin h A x)) =
      ∫ x in A, inner ℝ (graphStiffness (gradientWithin h A x) (gradientWithin f A x))
        (gradient φ x) := by
  let F (x : Coord n) := graphStiffness (gradientWithin h A x) (gradientWithin f A x)
  let e (i : Fin n) : Coord n := EuclideanSpace.basisFun (Fin n) ℝ i
  let Fᵢ (i : Fin n) (x : Coord n) := F x i
  let proj (i : Fin n) : Coord n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have hF : ContDiffOn ℝ 1 F A := graph_flux_contDiffOn hA hh hf
  have hFi (i : Fin n) : ContDiffOn ℝ 1 (Fᵢ i) A :=
    (proj i).contDiff.comp_contDiffOn hF
  have hD (x : Coord n) (hx : x ∈ A) (i : Fin n) :
      fderivWithin ℝ (Fᵢ i) A x (e i) = (fderivWithin ℝ F A x (e i)) i := by
    have H := hF.differentiableOn (by simp) x hx
    have hd := (proj i).hasFDerivAt.comp_hasFDerivWithinAt x H.hasFDerivWithinAt
    exact congrArg (fun L : Coord n →L[ℝ] ℝ => L (e i))
      (hd.fderivWithin (hA.uniqueDiffOn x hx))
  obtain ⟨hφreg, hφc, hφs⟩ := hφ
  let l (i : Fin n) (x : Coord n) := -(fderivWithin ℝ (Fᵢ i) A x (e i)) * φ x
  let r (i : Fin n) (x : Coord n) := Fᵢ i x * fderiv ℝ φ x (e i)
  have hl (i : Fin n) : IntegrableOn (l i) A := by
    have hC : ContinuousOn (fun x => fderivWithin ℝ (Fᵢ i) A x (e i)) A :=
      ((hFi i).continuousOn_fderivWithin hA.uniqueDiffOn (by simp)).clm_apply continuousOn_const
    have H := (integrable_mul_compact_test hA hC hφreg.continuous hφc hφs).neg
    change Integrable (fun x => -(fderivWithin ℝ (Fᵢ i) A x (e i) * φ x)) at H
    simpa only [IntegrableOn, l, neg_mul] using H.restrict (s := A)
  have hr (i : Fin n) : IntegrableOn (r i) A := by
    have hC : Continuous (fun x => fderiv ℝ φ x (e i)) :=
      (hφreg.continuous_fderiv (by simp)).clm_apply continuous_const
    have hK := (show HasCompactSupport φ from hφc).fderiv_apply ℝ (e i)
    have hS := (tsupport_fderiv_apply_subset ℝ (e i)).trans hφs
    exact (integrable_mul_compact_test hA (hFi i).continuousOn hC hK hS).restrict
  calc
    _ = ∫ x in A, ∑ i : Fin n, l i x := by
      apply setIntegral_congr_fun hA.measurableSet
      intro x hx
      have hw : 0 < graphWeight (gradientWithin h A x) := Real.sqrt_pos.2 (by positivity)
      have hB : LinearMap.trace ℝ (Coord n) (fderivWithin ℝ F A x).toLinearMap =
          ∑ i, fderivWithin ℝ (Fᵢ i) A x (e i) := by
        rw [partial_trace]
        exact Finset.sum_congr rfl fun i _ => (hD x hx i).symm
      change -( (graphWeight (gradientWithin h A x))⁻¹ *
        LinearMap.trace ℝ (Coord n) (fderivWithin ℝ F A x).toLinearMap) * φ x *
        graphWeight (gradientWithin h A x) = _
      rw [hB]
      simp only [l, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      field_simp [hw.ne']
    _ = ∑ i : Fin n, ∫ x in A, l i x := integral_finsetSum _ (fun i _ => hl i)
    _ = ∑ i : Fin n, ∫ x in A, r i x := by
      exact Finset.sum_congr rfl fun i _ =>
        partial_integration hA (hFi i) ⟨hφreg, hφc, hφs⟩ (e i)
    _ = ∫ x in A, ∑ i : Fin n, r i x := (integral_finsetSum _ (fun i _ => hr i)).symm
    _ = _ := by
      apply setIntegral_congr_fun hA.measurableSet
      intro x _
      change ∑ i, r i x = inner ℝ (F x) (gradient φ x)
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      unfold r Fᵢ e
      rw [coordinate_gradient_apply, Real.inner_apply]


end OMA.S_mo_94416

namespace Mo94416

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology Interval

section IntegratedWeakBalance

-- The Lipschitz composition estimate also works on the pinned Mathlib 4.33.1.
private theorem lipschitz_comp_ac {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : NNReal} {f : X → Y} (hf : LipschitzWith K f) {g : ℝ → X} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  apply squeeze_zero' ?_ ?_ (by simpa using Tendsto.const_mul (K : ℝ) h)
  · exact .of_forall fun _ ↦ by positivity
  rw [eventually_inf_principal]
  filter_upwards with (n, I) _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hf.dist_le_mul _ _

private theorem absolutelyContinuous_primitive
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → F} {T : ℝ} (hu : IntervalIntegrable u volume 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in (0 : ℝ)..t, u s) 0 T := by
  let U := fun t => ∫ s in (0 : ℝ)..t, u s
  let N := fun t => ∫ s in (0 : ℝ)..t, ‖u s‖
  have hN : AbsolutelyContinuousOnInterval N 0 T :=
    hu.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  rw [absolutelyContinuousOnInterval_iff] at hN ⊢
  intro ε hε
  obtain ⟨δ, hδ, hparts⟩ := hN ε hε
  refine ⟨δ, hδ, fun P hP hlen => lt_of_le_of_lt ?_ (hparts P hP hlen)⟩
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h₁, h₂⟩ := hP.left i hi
  have distBound (s t : ℝ) (hs : s ∈ uIcc 0 T) (ht : t ∈ uIcc 0 T) (hst : s ≤ t) :
      dist (U t) (U s) ≤ dist (N t) (N s) := by
    have hsmall (x : ℝ) (hx : x ∈ uIcc 0 T) : uIcc 0 x ⊆ uIcc 0 T :=
      uIcc_subset_uIcc (by simp) hx
    unfold U N
    rw [dist_eq_norm, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hu.mono_set (hsmall t ht))
        (hu.mono_set (hsmall s hs)),
      intervalIntegral.integral_interval_sub_left (hu.norm.mono_set (hsmall t ht))
        (hu.norm.mono_set (hsmall s hs))]
    exact (intervalIntegral.norm_integral_le_integral_norm hst).trans (le_abs_self _)
  rcases le_total (P.2 i).1 (P.2 i).2 with h | h
  · rw [dist_comm (U (P.2 i).1), dist_comm (N (P.2 i).1)]
    exact distBound _ _ h₁ h₂ h
  · exact distBound _ _ h₂ h₁ h

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness for the integrated weak heat balance in the form domain. No time
differentiability of the trajectory, mass-bounded stiffness, or finite
dimensionality is required. -/
theorem integrated_weak_balance_zero (j : V →L[ℝ] H) (hj : Function.Injective j)
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : ∀ v, 0 ≤ a v v)
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ → V) (hu : IntervalIntegrable u volume 0 T)
    (hbal : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      ∀ z, ⟪j (u t), j z⟫ + a (∫ s in (0 : ℝ)..t, u s) z = 0) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 T → u t = 0 := by
  let U := fun t => ∫ s in (0 : ℝ)..t, u s
  let e := fun t => ‖j (U t)‖ ^ 2
  have hU_ac : AbsolutelyContinuousOnInterval U 0 T := absolutelyContinuous_primitive hu
  have hjLip : LipschitzWith ‖j‖₊ j :=
    lipschitzWith_iff_dist_le_mul.mpr j.dist_le_opNorm
  have hN_ac : AbsolutelyContinuousOnInterval (fun t => ‖j (U t)‖) 0 T :=
    lipschitz_comp_ac lipschitzWith_one_norm
      (lipschitz_comp_ac hjLip hU_ac)
  have hE_ac : AbsolutelyContinuousOnInterval e 0 T := by
    simpa only [e, pow_two, ← Pi.mul_def] using hN_ac.mul hN_ac
  have hDer : ∀ᵐ t ∂volume, t ∈ Icc 0 T → HasDerivAt U (u t) t := by
    filter_upwards [hu.ae_hasDerivAt_integral] with t ht htI
    exact ht (by simpa [uIcc_of_le hT] using htI) 0 (by simp)
  have hnonpos : ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv e t ≤ 0 := by
    filter_upwards [hDer, hbal] with t hd hb ht
    have h := (j.hasFDerivAt.comp_hasDerivAt t (hd ht)).norm_sq
    change HasDerivAt e (2 * ⟪j (U t), j (u t)⟫) t at h
    rw [h.deriv, ← real_inner_comm (j (U t)) (j (u t))]
    linarith [hb ht (U t), ha (U t)]
  have hUz (t : ℝ) (ht : t ∈ Icc 0 T) : U t = 0 := by
    have hSub : uIcc (0 : ℝ) t ⊆ uIcc 0 T :=
      uIcc_subset_uIcc (by simp) (by simpa [uIcc_of_le hT] using ht)
    have hFTC := (hE_ac.mono hSub).integral_deriv_eq_sub
    have hInt : 0 ≤ ∫ s in (0 : ℝ)..t, -(deriv e s) := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      change ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ -deriv e s
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hnonpos] with s hs hsI
      exact neg_nonneg.mpr (hs ⟨hsI.1, hsI.2.trans ht.2⟩)
    rw [intervalIntegral.integral_neg, hFTC] at hInt
    have h0 : e 0 = 0 := by simp [e, U]
    have hz : ‖j (U t)‖ = 0 := by
      change -(e t - e 0) ≥ 0 at hInt
      rw [h0] at hInt
      dsimp [e] at hInt
      nlinarith
    apply hj
    simpa using norm_eq_zero.mp hz
  have hL : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 := by simp [ae_iff]
  have hR : ∀ᵐ (t : ℝ) ∂volume, t ≠ T := by simp [ae_iff]
  filter_upwards [hDer, hL, hR] with t hd hL hR ht
  have hnhds : Ioo 0 T ∈ 𝓝 t :=
    Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm hL)) (lt_of_le_of_ne ht.2 hR)
  have heq : U =ᶠ[𝓝 t] (fun _ => 0) :=
    Filter.eventually_of_mem hnhds fun s hs => hUz s ⟨hs.1.le, hs.2.le⟩
  rw [← (hd ht).deriv, heq.deriv_eq, deriv_const]

theorem integrated_weak_balance_unique (j : V →L[ℝ] H) (hj : Function.Injective j)
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : ∀ v, 0 ≤ a v v)
    {T : ℝ} (hT : 0 ≤ T) (f : H) (u v : ℝ → V)
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (huEq : ∀ᵐ t ∂volume, t ∈ Icc 0 T → ∀ z,
      ⟪j (u t), j z⟫ + a (∫ s in (0 : ℝ)..t, u s) z = ⟪f, j z⟫)
    (hvEq : ∀ᵐ t ∂volume, t ∈ Icc 0 T → ∀ z,
      ⟪j (v t), j z⟫ + a (∫ s in (0 : ℝ)..t, v s) z = ⟪f, j z⟫) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 T → u t = v t := by
  have h := integrated_weak_balance_zero j hj a ha hT (fun t => u t - v t) (hu.sub hv)
  have hsub : ∀ᵐ (t : ℝ) ∂volume, t ∈ Icc 0 T → ∀ z,
      ⟪j (u t - v t), j z⟫ + a (∫ s in (0 : ℝ)..t, (u s - v s)) z = 0 := by
    filter_upwards [huEq, hvEq] with t hut hvt ht z
    have hI : uIcc (0 : ℝ) t ⊆ uIcc 0 T :=
      uIcc_subset_uIcc (by simp) (by simpa [uIcc_of_le hT] using ht)
    rw [intervalIntegral.integral_sub (hu.mono_set hI) (hv.mono_set hI),
      map_sub, inner_sub_left, map_sub, sub_apply]
    linarith [hut ht z, hvt ht z]
  filter_upwards [h hsub] with t ht htI
  exact sub_eq_zero.mp (ht htI)

/-- The corresponding mass-space traces, if continuous, coincide at all times
including the interval endpoints. -/
theorem integrated_weak_trace_unique (j : V →L[ℝ] H) (hj : Function.Injective j)
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : ∀ v, 0 ≤ a v v)
    {T : ℝ} (hT : 0 < T) (f : H) (u v : ℝ → V) (U W : ℝ → H)
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (hU : ContinuousOn U (Icc 0 T)) (hW : ContinuousOn W (Icc 0 T))
    (huTrace : ∀ᵐ t ∂volume, t ∈ Icc 0 T → U t = j (u t))
    (hvTrace : ∀ᵐ t ∂volume, t ∈ Icc 0 T → W t = j (v t))
    (huEq : ∀ᵐ t ∂volume, t ∈ Icc 0 T → ∀ z,
      ⟪j (u t), j z⟫ + a (∫ s in (0 : ℝ)..t, u s) z = ⟪f, j z⟫)
    (hvEq : ∀ᵐ t ∂volume, t ∈ Icc 0 T → ∀ z,
      ⟪j (v t), j z⟫ + a (∫ s in (0 : ℝ)..t, v s) z = ⟪f, j z⟫) :
    EqOn U W (Icc 0 T) := by
  apply Measure.eqOn_Icc_of_ae_eq volume hT.ne _ hU hW
  change ∀ᵐ t ∂volume.restrict (Icc 0 T), U t = W t
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [
    integrated_weak_balance_unique j hj a ha hT.le f u v hu hv huEq hvEq,
    huTrace, hvTrace] with t he ha hb ht
  rw [ha ht, hb ht, he ht]

end IntegratedWeakBalance

end Mo94416

namespace OMA.S_mo_94416

open MeasureTheory Set
open scoped ContDiff

private theorem gradient_add_of_contDiff {n : ℕ} {f g : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradient (f + g) = gradient f + gradient g := by
  ext x : 1
  apply (InnerProductSpace.toDual ℝ (Coord n)).injective
  simp only [Pi.add_apply, map_add, toDual_gradient]
  exact fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)

private theorem gradient_smul_of_contDiff {n : ℕ} {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    gradient (c • f) = c • gradient f := by
  ext x : 1
  apply (InnerProductSpace.toDual ℝ (Coord n)).injective
  simp only [Pi.smul_apply, map_smul, toDual_gradient]
  exact fderiv_const_smul (hf.differentiable (by simp) x) c

private theorem energyGradient_add {n : ℕ} {A : Set (Coord n)} {h f g : Coord n → ℝ}
    (hf : SmoothTest A f) (hg : SmoothTest A g) :
    energyGradient A h (f + g) = energyGradient A h f + energyGradient A h g := by
  funext x
  simp only [energyGradient, gradient_add_of_contDiff hf.1 hg.1, Pi.add_apply,
    graphStiffnessSqrt, inner_add_right, add_div, smul_add, add_smul]
  abel

private theorem energyGradient_smul {n : ℕ} {A : Set (Coord n)} {h f : Coord n → ℝ}
    (hf : SmoothTest A f) (c : ℝ) :
    energyGradient A h (c • f) = c • energyGradient A h f := by
  funext x
  simp only [energyGradient, gradient_smul_of_contDiff hf.1 c, Pi.smul_apply,
    graphStiffnessSqrt, inner_smul_right, smul_sub, smul_smul, mul_div_assoc]
  rw [mul_comm (Real.sqrt (graphWeight (gradientWithin h A x))) c]

private theorem energyGradient_zero {n : ℕ} {A : Set (Coord n)} {h : Coord n → ℝ} :
    energyGradient A h (0 : Coord n → ℝ) = 0 := by
  have haz : SmoothTest A (0 : Coord n → ℝ) := by
    refine ⟨?_, ?_, ?_⟩
    · exact contDiff_const
    · simp
    · simp
  simpa only [zero_smul] using (energyGradient_smul (h := h) haz (0 : ℝ))

private theorem smoothTest_add {n : ℕ} {A : Set (Coord n)} {f g : Coord n → ℝ}
    (hf : SmoothTest A f) (hg : SmoothTest A g) : SmoothTest A (f + g) := by
  have hsup : tsupport (f + g) ⊆ tsupport f ∪ tsupport g :=
    tsupport_binop_subset (· + ·) (add_zero 0) f g
  exact ⟨hf.1.add hg.1, (hf.2.1.union hg.2.1).of_isClosed_subset
    (isClosed_tsupport _) hsup, hsup.trans (union_subset hf.2.2 hg.2.2)⟩

private theorem smoothTest_smul {n : ℕ} {A : Set (Coord n)} {f : Coord n → ℝ}
    (hf : SmoothTest A f) (c : ℝ) : SmoothTest A (c • f) := by
  have hsup : tsupport (c • f) ⊆ tsupport f :=
    tsupport_smul_subset_right (fun _ => c) f
  exact ⟨hf.1.const_smul c, hf.2.1.of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup.trans hf.2.2⟩

/-- Smooth compactly supported functions and their weighted gradients form a linear subspace. -/
noncomputable def smoothGraph {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    Submodule ℝ (Mass A h × Energy A) where
  carrier := {v | ∃ (φ : Coord n → ℝ), SmoothTest A φ ∧
    ∃ (hu : MemLp φ 2 (surfaceMeasure A h))
      (hv : MemLp (energyGradient A h φ) 2 (volume.restrict A)),
      v = (hu.toLp φ, hv.toLp (energyGradient A h φ))}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, by simp, by simp⟩, MemLp.zero,
      energyGradient_zero.symm ▸ MemLp.zero, ?_⟩
    change (0, 0) = _
    simp [energyGradient_zero]
  add_mem' := by
    rintro _ _ ⟨f, hf, hfm, hfe, rfl⟩ ⟨g, hg, hgm, hge, rfl⟩
    have hgD := energyGradient_add (h := h) hf hg
    have hsum : MemLp (energyGradient A h (f + g)) 2 (volume.restrict A) := hgD.symm ▸ hfe.add hge
    refine ⟨f + g, smoothTest_add hf hg, hfm.add hgm, hsum, ?_⟩
    apply Prod.ext
    · exact (MemLp.toLp_add hfm hgm).symm
    · rw [Prod.snd_add, ← MemLp.toLp_add hfe hge]
      exact MemLp.toLp_congr (hfe.add hge) hsum (Filter.Eventually.of_forall (congrFun hgD.symm))
  smul_mem' := by
    rintro c _ ⟨f, hf, hfm, hfe, rfl⟩
    have hgD := energyGradient_smul (h := h) hf c
    have hscaled : MemLp (energyGradient A h (c • f)) 2 (volume.restrict A) :=
      hgD.symm ▸ hfe.const_smul c
    refine ⟨c • f, smoothTest_smul hf c, hfm.const_smul c, hscaled, ?_⟩
    apply Prod.ext
    · exact (MemLp.toLp_const_smul c hfm).symm
    · change c • hfe.toLp _ = hscaled.toLp _
      rw [← MemLp.toLp_const_smul c hfe]
      exact MemLp.toLp_congr (hfe.const_smul c) hscaled (Filter.Eventually.of_forall (congrFun hgD.symm))

theorem formDomain_eq_closedSmoothGraph {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    formDomain A h = ((smoothGraph A h).topologicalClosure : Set (Mass A h × Energy A)) := by
  rw [Submodule.topologicalClosure_coe]
  unfold formDomain smoothGraph
  rfl

/-- The closed graph with the Hilbert product norm. -/
noncomputable def formHilbertSubmodule {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    Submodule ℝ (WithLp 2 (Mass A h × Energy A)) :=
  (smoothGraph A h).topologicalClosure.comap (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Mass A h) (Energy A)).toLinearMap

abbrev FormHilbert {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :=
  ↥(formHilbertSubmodule A h)

theorem mem_formHilbertSubmodule {n : ℕ} {A : Set (Coord n)} {h : Coord n → ℝ}
    (z : WithLp 2 (Mass A h × Energy A)) :
    z ∈ formHilbertSubmodule A h ↔ WithLp.ofLp z ∈ formDomain A h := by
  rw [formDomain_eq_closedSmoothGraph]
  rfl

theorem formHilbertSubmodule_closed {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    IsClosed (formHilbertSubmodule A h : Set (WithLp 2 (Mass A h × Energy A))) := by
  have heq : (formHilbertSubmodule A h : Set (WithLp 2 (Mass A h × Energy A))) =
      (WithLp.ofLp (p := 2)) ⁻¹' formDomain A h :=
    Set.ext (mem_formHilbertSubmodule (A := A) (h := h))
  rw [heq]
  exact (show IsClosed (formDomain A h) from isClosed_closure).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Mass A h) (Energy A)).continuous

noncomputable instance {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    CompleteSpace (FormHilbert A h) :=
  (formHilbertSubmodule_closed A h).isComplete.completeSpace_coe

noncomputable def formInclusion {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    FormHilbert A h →L[ℝ] Mass A h :=
  (WithLp.fstL 2 ℝ (Mass A h) (Energy A)).comp (formHilbertSubmodule A h).subtypeL

noncomputable def formGradient {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    FormHilbert A h →L[ℝ] Energy A :=
  (WithLp.sndL 2 ℝ (Mass A h) (Energy A)).comp (formHilbertSubmodule A h).subtypeL

theorem formInclusion_norm_le {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    ‖formInclusion A h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  change ‖z.val.fst‖ ≤ 1 * ‖z.val‖
  simpa only [one_mul] using WithLp.norm_fst_le (Mass A h) z.val

theorem formHilbert_inner {n : ℕ} {A : Set (Coord n)} {h : Coord n → ℝ}
    (v w : FormHilbert A h) :
    inner ℝ v w = inner ℝ (formInclusion A h v) (formInclusion A h w) +
      inner ℝ (formGradient A h v) (formGradient A h w) := rfl

theorem formInclusion_injective {n : ℕ} {A : Set (Coord n)} {h : Coord n → ℝ}
    (hclosed : ∀ e : Energy A, (0, e) ∈ formDomain A h → e = 0) :
    Function.Injective (formInclusion A h) := by
  apply (formInclusion A h).toLinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hz0 : (WithLp.ofLp z.val).1 = 0 := hz
  have hm := (mem_formHilbertSubmodule z.val).mp z.property
  have he : (WithLp.ofLp z.val).2 = 0 := by
    apply hclosed
    rwa [← hz0, Prod.mk.eta]
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext hz0 he


end OMA.S_mo_94416

namespace OMA.S_mo_94416

open MeasureTheory Set Filter
open scoped ENNReal Interval ContDiff Topology

private theorem graphWeight_one_le {n : ℕ} (p : Coord n) : 1 ≤ graphWeight p := by
  unfold graphWeight
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖p‖])

private theorem restrict_le_surfaceMeasure {n : ℕ} (A : Set (Coord n)) (h : Coord n → ℝ) :
    volume.restrict A ≤ surfaceMeasure A h := by
  have hw : (volume.restrict A).withDensity 1 ≤ surfaceMeasure A h :=
    withDensity_mono (ae_of_all _ fun x =>
      ENNReal.one_le_ofReal.mpr (graphWeight_one_le (gradientWithin h A x)))
  simpa only [withDensity_one] using hw

private theorem graphSqrt_symm {n : ℕ} (p z y : Coord n) :
    inner ℝ (graphStiffnessSqrt p z) y = inner ℝ (graphStiffnessSqrt p y) z := by
  simp only [graphStiffnessSqrt, inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm z y]
  ring

private theorem graphSqrt_const_contDiffOn {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) (y : Coord n) :
    ContDiffOn ℝ 1 (fun x => graphStiffnessSqrt (gradientWithin h A x) y) A := by
  have hp : ContDiffOn ℝ 1 (gradientWithin h A) A :=
    (InnerProductSpace.toDual ℝ (Coord n)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn (hh.fderivWithin hA.uniqueDiffOn (by norm_num))
  have hOne : ContDiffOn ℝ 1 (fun _ : Coord n => (1 : ℝ)) A := contDiffOn_const
  have hrad : ContDiffOn ℝ 1 (fun x => 1 + ‖gradientWithin h A x‖ ^ 2) A := by
    simpa only [real_inner_self_eq_norm_sq] using hOne.add (hp.inner ℝ hp)
  have hw : ContDiffOn ℝ 1 (fun x => graphWeight (gradientWithin h A x)) A :=
    hrad.sqrt (fun _ _ => (show (0 : ℝ) < 1 + _ from by positivity).ne')
  have hwpos (x : Coord n) : 0 < graphWeight (gradientWithin h A x) :=
    zero_lt_one.trans_le (graphWeight_one_le _)
  have hsw := hw.sqrt (fun x _ => (hwpos x).ne')
  have hd := hsw.mul (hw.add hOne)
  have hdn (x : Coord n) : Real.sqrt (graphWeight (gradientWithin h A x)) *
      (graphWeight (gradientWithin h A x) + 1) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.2 (hwpos x)) (by linarith [hwpos x])).ne'
  exact (hsw.smul contDiffOn_const).sub
    (((hp.inner ℝ contDiffOn_const).div hd (fun x _ => hdn x)).smul hp)

private theorem testSqrt_contDiff {n : ℕ} {A : Set (Coord n)}
    (hA : IsOpen A) {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A)
    {ψ : Coord n → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : tsupport ψ ⊆ A) (c : Coord n) :
    ContDiff ℝ 1 (fun x => ψ x • graphStiffnessSqrt (gradientWithin h A x) c) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ A
  · exact hψ.contDiffAt.smul
      ((graphSqrt_const_contDiffOn hA hh c x hx).contDiffAt (hA.mem_nhds hx))
  have hxψ : x ∉ tsupport ψ := fun hm => hx (hψs hm)
  have hz : (fun y => ψ y • graphStiffnessSqrt (gradientWithin h A y) c) =ᶠ[𝓝 x]
      (fun _ => (0 : Coord n)) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hxψ] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  exact contDiffAt_const.congr_of_eventuallyEq hz

private theorem testSqrt_inner {n : ℕ} {A : Set (Coord n)} (h φ ψ : Coord n → ℝ)
    (c : Coord n) (x : Coord n) :
    inner ℝ (energyGradient A h φ x) (ψ x • c) =
      inner ℝ (ψ x • graphStiffnessSqrt (gradientWithin h A x) c) (gradient φ x) := by
  rw [energyGradient, real_inner_smul_right, real_inner_smul_left, graphSqrt_symm]

private theorem gradient_inner_integration_by_parts {n : ℕ} {A : Set (Coord n)}
    (hA : IsOpen A) {φ : Coord n → ℝ} (hφ : SmoothTest A φ)
    {F : Coord n → Coord n} (hF : ContDiff ℝ 1 F) :
    (∫ x in A, inner ℝ (F x) (gradient φ x)) =
      ∑ i : Fin n, ∫ x in A, -(fderiv ℝ (fun y => F y i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)) * φ x := by
  let e (i : Fin n) : Coord n := EuclideanSpace.basisFun (Fin n) ℝ i
  let Fᵢ (i : Fin n) (x : Coord n) := F x i
  let r (i : Fin n) (x : Coord n) := Fᵢ i x * fderiv ℝ φ x (e i)
  have hFi (i : Fin n) : ContDiff ℝ 1 (Fᵢ i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) i).contDiff.comp hF
  have hr (i : Fin n) : IntegrableOn (r i) A := by
    have hC : Continuous (fun x => fderiv ℝ φ x (e i)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hK := (show HasCompactSupport φ from hφ.2.1).fderiv_apply ℝ (e i)
    have hS := (tsupport_fderiv_apply_subset ℝ (e i)).trans hφ.2.2
    exact (integrable_mul_compact_test hA (hFi i).continuous.continuousOn hC hK hS).restrict
  calc
    _ = ∫ x in A, ∑ i : Fin n, r i x := by
      apply setIntegral_congr_fun hA.measurableSet
      intro x _
      change inner ℝ (F x) (gradient φ x) = ∑ i, r i x
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      unfold r Fᵢ e
      rw [coordinate_gradient_apply, Real.inner_apply]
    _ = ∑ i : Fin n, ∫ x in A, r i x := integral_finsetSum _ (fun i _ => hr i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← partial_integration hA (hFi i).contDiffOn hφ (e i)]
      apply setIntegral_congr_fun hA.measurableSet
      intro x hx
      change -(fderivWithin ℝ (Fᵢ i) A x (e i)) * φ x =
        -(fderiv ℝ (Fᵢ i) x (e i)) * φ x
      rw [fderivWithin_of_isOpen hA hx]

private theorem inner_toLp_eq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem formDomain_test_vanishing {n : ℕ} {A : Set (Coord n)}
    (hA : IsOpen A) {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A)
    {u : Energy A} (hu : (0, u) ∈ formDomain A h)
    {ψ : Coord n → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ A) (c : Coord n) :
    (∫ x in A, ψ x * inner ℝ (u x) c) = 0 := by
  let F (x : Coord n) := ψ x • graphStiffnessSqrt (gradientWithin h A x) c
  let G (x : Coord n) := ψ x • c
  let D (i : Fin n) (x : Coord n) := -fderiv ℝ (fun y => F y i) x
    (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hF : ContDiff ℝ 1 F := testSqrt_contDiff hA hh hψ hψs c
  have hFᵢ (i : Fin n) : ContDiff ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) i).contDiff.comp hF
  have hFᵢc (i : Fin n) : HasCompactSupport (fun x => F x i) := by
    apply hψc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx
    by_contra hzero
    simp only [Function.mem_support, not_not] at hx hzero
    exact hx (by simp [F, hzero])
  have hD (i : Fin n) : MemLp (D i) 2 (volume.restrict A) := by
    have hC := ((hFᵢ i).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.basisFun (Fin n) ℝ i))
    have hK := (hFᵢc i).fderiv_apply ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
    exact hC.neg.memLp_of_hasCompactSupport hK.neg
  have hG : MemLp G 2 (volume.restrict A) :=
    (hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (hψc.smul_right : HasCompactSupport G)
  have hle : volume.restrict A ≤ (1 : ℝ≥0∞) • surfaceMeasure A h := by
    simpa only [one_smul] using restrict_le_surfaceMeasure A h
  let R : Mass A h →L[ℝ] Lp ℝ 2 (volume.restrict A) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hle
  let S : Set (Mass A h × Energy A) := {v |
    inner ℝ v.2 (hG.toLp G) = ∑ i : Fin n, inner ℝ (R v.1) ((hD i).toLp (D i))}
  have hS : IsClosed S := by
    apply isClosed_eq
    · exact continuous_snd.inner continuous_const
    · fun_prop
  have hPairs : {v | ∃ (φ : Coord n → ℝ), SmoothTest A φ ∧
      ∃ (hm : MemLp φ 2 (surfaceMeasure A h))
        (he : MemLp (energyGradient A h φ) 2 (volume.restrict A)),
        v = (hm.toLp φ, he.toLp (energyGradient A h φ))} ⊆ S := by
    rintro _ ⟨φ, hφ, hm, he, rfl⟩
    change inner ℝ (he.toLp _) (hG.toLp _) = ∑ i : Fin n, inner ℝ (R (hm.toLp φ)) ((hD i).toLp (D i))
    have hφU := hm.mono_measure (restrict_le_surfaceMeasure A h)
    have hR : R (hm.toLp φ) = hφU.toLp φ := by
      apply Lp.ext
      have hR₀ := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1)
        (by simp) hle (hm.toLp φ)
      exact hR₀.trans (((Measure.absolutelyContinuous_of_le (restrict_le_surfaceMeasure A h)).ae_eq
        hm.coeFn_toLp).trans hφU.coeFn_toLp.symm)
    rw [hR, inner_toLp_eq he hG]
    simp_rw [inner_toLp_eq hφU]
    have hi := gradient_inner_integration_by_parts hA hφ hF
    calc
      _ = ∫ x in A, inner ℝ (F x) (gradient φ x) := by
        exact integral_congr_ae (ae_of_all _ (testSqrt_inner h φ ψ c))
      _ = _ := by
        rw [hi]
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change D i x * φ x = inner ℝ (φ x) (D i x)
          rw [Real.inner_apply, mul_comm]
  have hz : (0, u) ∈ S := hS.closure_subset (closure_mono hPairs hu)
  change inner ℝ u (hG.toLp _) = ∑ i : Fin n, inner ℝ (R 0) ((hD i).toLp (D i)) at hz
  simp only [map_zero, inner_zero_left, Finset.sum_const_zero] at hz
  rw [L2.inner_def] at hz
  convert hz using 1
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx]
  exact (real_inner_smul_right (u x) c (ψ x)).symm

theorem formDomain_closable {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) {u : Energy A}
    (hu : (0, u) ∈ formDomain A h) : u = 0 := by
  apply Lp.ext
  have hcoord (i : Fin n) : ∀ᵐ x ∂volume.restrict A, u x i = 0 := by
    let c := EuclideanSpace.basisFun (Fin n) ℝ i
    have hc (z : Coord n) : inner ℝ z c = z i := by
      change inner ℝ z (EuclideanSpace.basisFun (Fin n) ℝ i) = z i
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      simp
    have hLoc : LocallyIntegrableOn (fun x => u x i) A volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((((Lp.memLp u).continuousLinearMap_comp
          (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) i)).locallyIntegrable) (by norm_num))
    rw [ae_restrict_iff' hA.measurableSet]
    apply hA.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro ψ hψ hψc hψs
    simp only [smul_eq_mul]
    have hz : (∫ x in A, ψ x * u x i) = 0 := by
      simpa only [hc] using
        formDomain_test_vanishing hA hh hu (hψ.of_le (by simp)) hψc hψs c
    rw [← integral_indicator hA.measurableSet] at hz
    convert hz using 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ A
      · simp [hx]
      · have hzψ := image_eq_zero_of_notMem_tsupport (f := ψ) (fun hm => hx (hψs hm))
        simp [hx, hzψ]
  filter_upwards [(ae_all_iff.2 hcoord), Lp.coeFn_zero (E := Coord n) (p := 2)
    (μ := volume.restrict A)] with x hx hzero
  rw [hzero]
  ext i
  exact hx i


private theorem gradientWithin_continuousOn_graph {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) :
    ContinuousOn (gradientWithin h A) A :=
  ((InnerProductSpace.toDual ℝ (Coord n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hh.fderivWithin hA.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).continuousOn

private theorem weight_continuousOn_graph {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) :
    ContinuousOn (fun x => graphWeight (gradientWithin h A x)) A :=
  (continuousOn_const.add ((gradientWithin_continuousOn_graph hA hh).norm.pow 2)).sqrt

theorem smoothTest_memLp_mass {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) {φ : Coord n → ℝ}
    (hφ : SmoothTest A φ) : MemLp φ 2 (surfaceMeasure A h) := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hw := (weight_continuousOn_graph hA hh).mono hφ.2.2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw
  have hKfin : surfaceMeasure A h K ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
      (hK.measure_lt_top (μ := volume.restrict A)).ne) ?_
    unfold surfaceMeasure
    rw [withDensity_apply _ hK.measurableSet, ← Measure.restrict_apply_univ K,
      ← lintegral_const (μ := (volume.restrict A).restrict K)]
    refine lintegral_mono_ae ((ae_restrict_iff' hK.measurableSet).2 ?_)
    exact ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
  have hbounded := hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 (surfaceMeasure A h)
  exact hbounded.mono_exponent_of_measure_support_ne_top (s := K)
    (fun _ => image_eq_zero_of_notMem_tsupport) hKfin le_top

private theorem gradient_zero_outside_tsupport {n : ℕ} {φ : Coord n → ℝ} {x : Coord n}
    (hx : x ∉ tsupport φ) : gradient φ x = 0 := by
  apply (InnerProductSpace.toDual ℝ (Coord n)).injective
  rw [toDual_gradient, map_zero]
  exact image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
    (fun hx' => hx (tsupport_fderiv_subset ℝ hx'))

theorem smoothTest_memLp_energy {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) {φ : Coord n → ℝ}
    (hφ : SmoothTest A φ) : MemLp (energyGradient A h φ) 2 (volume.restrict A) := by
  have hgrad : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (Coord n)).symm.continuous.comp
      (hφ.1.continuous_fderiv (by simp))
  have hp := gradientWithin_continuousOn_graph hA hh
  have hw := weight_continuousOn_graph hA hh
  have hsw := hw.sqrt
  have hOne : ContinuousOn (fun _ : Coord n => (1 : ℝ)) A := continuousOn_const
  have hden := hsw.mul (hw.add hOne)
  have hn (x : Coord n) : Real.sqrt (graphWeight (gradientWithin h A x)) *
      (graphWeight (gradientWithin h A x) + 1) ≠ 0 := by
    have hpos := graphWeight_one_le (gradientWithin h A x)
    exact (mul_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)).ne'
  have hC : ContinuousOn (energyGradient A h φ) A :=
    (hsw.smul hgrad.continuousOn).sub
      (((hp.inner hgrad.continuousOn).div hden (fun x _ => hn x)).smul hp)
  have hzero (x : Coord n) (hx : x ∉ tsupport φ) : energyGradient A h φ x = 0 := by
    simp [energyGradient, gradient_zero_outside_tsupport hx, graphStiffnessSqrt]
  have hSupport : tsupport (energyGradient A h φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hb
    exact hx (hzero x hb)
  refine (continuous_iff_continuousAt.2 (fun x => ?_)).memLp_of_hasCompactSupport
    (hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hSupport : HasCompactSupport (energyGradient A h φ))
  by_cases hx : x ∈ A
  · exact (hC x hx).continuousAt (hA.mem_nhds hx)
  have hz : energyGradient A h φ =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun hz => hx (hφ.2.2 hz))]
      with y hy using hzero y hy
  exact continuousAt_const.congr hz.symm

private theorem locallyIntegrable_weighted_mass {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) (u : Mass A h) :
    LocallyIntegrableOn (fun x => graphWeight (gradientWithin h A x) * u x) A volume := by
  have hu := locallyIntegrableOn_of_locallyIntegrable_restrict
    (((Lp.memLp u).mono_measure (restrict_le_surfaceMeasure A h)).locallyIntegrable (by norm_num))
  refine (locallyIntegrableOn_iff hA.isLocallyClosed).2 fun K hKA hK => ?_
  exact IntegrableOn.continuousOn_mul ((weight_continuousOn_graph hA hh).mono hKA)
    (hu.integrableOn_compact_subset hKA hK) hK

theorem mass_eq_zero_of_orthogonal_smoothTests {n : ℕ} {A : Set (Coord n)}
    (hA : IsOpen A) {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A)
    (u : Mass A h)
    (hu : ∀ (φ : Coord n → ℝ) (_ : SmoothTest A φ) (hm : MemLp φ 2 (surfaceMeasure A h)),
      inner ℝ (hm.toLp φ) u = 0) : u = 0 := by
  let w (x : Coord n) := graphWeight (gradientWithin h A x)
  have hw := (weight_continuousOn_graph hA hh).aemeasurable (μ := volume) hA.measurableSet
  have hloc := locallyIntegrable_weighted_mass hA hh u
  have hw0 : ∀ᵐ x ∂volume, x ∈ A → w x * u x = 0 := by
    refine hA.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc hφs => ?_
    have ht : SmoothTest A φ := ⟨hφ, hφc, hφs⟩
    have hm := smoothTest_memLp_mass hA hh ht
    have hInner := hu φ ht hm
    rw [L2.inner_def] at hInner
    have hAew : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict A) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hw
    have hInt : (∫ x, φ x * u x ∂surfaceMeasure A h) = 0 := by
      convert hInner using 1
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      simp only [hx, Real.inner_apply]
    unfold surfaceMeasure at hInt
    rw [integral_withDensity_eq_integral_toReal_smul₀ hAew
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hInt
    simp only [smul_eq_mul] at hInt ⊢
    calc
      _ = ∫ x in A, φ x * (w x * u x) := by
        rw [← integral_indicator hA.measurableSet]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          by_cases hx : x ∈ A
          · simp [hx]
          · have hzero := image_eq_zero_of_notMem_tsupport (f := φ) (fun hm => hx (hφs hm))
            simp [hx, hzero]
      _ = _ := by
        convert hInt using 1
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change φ x * (w x * u x) = (ENNReal.ofReal (w x)).toReal * (φ x * u x)
          rw [ENNReal.toReal_ofReal (zero_le_one.trans (graphWeight_one_le _))]
          ring
  have huz : ∀ᵐ x ∂volume.restrict A, u x = 0 := by
    rw [ae_restrict_iff' hA.measurableSet]
    filter_upwards [hw0] with x hx hAx
    exact (mul_eq_zero.mp (hx hAx)).resolve_left (zero_lt_one.trans_le (graphWeight_one_le _)).ne'
  have huz' : ∀ᵐ x ∂surfaceMeasure A h, u x = 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le huz
  apply Lp.ext
  filter_upwards [huz', Lp.coeFn_zero (E := ℝ) (p := 2) (μ := surfaceMeasure A h)] with x hx h0
  exact hx.trans h0.symm

theorem dense_submodule_of_smoothTests {n : ℕ} {A : Set (Coord n)}
    (hA : IsOpen A) {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A)
    (K : Submodule ℝ (Mass A h))
    (hK : ∀ (φ : Coord n → ℝ), SmoothTest A φ →
      ∀ hm : MemLp φ 2 (surfaceMeasure A h), hm.toLp φ ∈ K) :
    Dense (K : Set (Mass A h)) := by
  have : CompleteSpace K.topologicalClosure :=
    K.isClosed_topologicalClosure.completeSpace_coe
  have hBot : K.topologicalClosureᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro u hu
    apply mass_eq_zero_of_orthogonal_smoothTests hA hh u
    intro φ hφ hm
    exact (Submodule.mem_orthogonal _ u).1 hu _ (K.le_topologicalClosure (hK φ hφ hm))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    (Submodule.orthogonal_eq_bot_iff.1 hBot), Submodule.top_coe]

theorem formDomain_fst_denseRange {n : ℕ} {A : Set (Coord n)}
    (hA : IsOpen A) {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A)
    (V : Submodule ℝ (Mass A h × Energy A))
    (hV : (V : Set (Mass A h × Energy A)) = formDomain A h) :
    DenseRange (fun v : V => v.val.1) := by
  let K := V.map (LinearMap.fst ℝ (Mass A h) (Energy A))
  change Dense (range (fun v : V => v.val.1))
  have hK : range (fun v : V => v.val.1) = (K : Set (Mass A h)) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  rw [hK]
  apply dense_submodule_of_smoothTests hA hh K
  intro φ hφ hm
  have he := smoothTest_memLp_energy hA hh hφ
  refine ⟨(hm.toLp φ, he.toLp (energyGradient A h φ)), ?_, rfl⟩
  change (hm.toLp φ, he.toLp (energyGradient A h φ)) ∈ (V : Set (Mass A h × Energy A))
  rw [hV]
  exact subset_closure ⟨φ, hφ, hm, he, rfl⟩

theorem formDomain_fst_injective {n : ℕ} {A : Set (Coord n)}
    (hA : IsOpen A) {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A)
    (V : Submodule ℝ (Mass A h × Energy A))
    (hV : (V : Set (Mass A h × Energy A)) = formDomain A h) :
    Function.Injective (fun v : V => v.val.1) := by
  intro x y hxy
  change x.val.1 = y.val.1 at hxy
  have hz : ((0, x.val.2 - y.val.2) : Mass A h × Energy A) ∈ formDomain A h := by
    rw [← hV]
    change (0, x.val.2 - y.val.2) ∈ V
    have hm := V.sub_mem x.property y.property
    change (x.val.1 - y.val.1, x.val.2 - y.val.2) ∈ V at hm
    simpa only [hxy, sub_self] using hm
  exact Subtype.ext (Prod.ext hxy (sub_eq_zero.mp (formDomain_closable hA hh hz)))


theorem formInclusion_dense {n : ℕ} {A : Set (Coord n)} (hA : IsOpen A)
    {h : Coord n → ℝ} (hh : ContDiffOn ℝ 2 h A) : DenseRange (formInclusion A h) := by
  let V := (smoothGraph A h).topologicalClosure
  have hV : (V : Set (Mass A h × Energy A)) = formDomain A h :=
    (formDomain_eq_closedSmoothGraph A h).symm
  have hd := formDomain_fst_denseRange hA hh V hV
  refine hd.mono ?_
  rintro _ ⟨v, rfl⟩
  let x := WithLp.toLp 2 v.val
  have hx : x ∈ formHilbertSubmodule A h := (mem_formHilbertSubmodule x).2 (hV ▸ v.property)
  exact ⟨⟨x, hx⟩, rfl⟩


end OMA.S_mo_94416

namespace OMA.S_mo_94416

open MeasureTheory Set
open scoped Interval

noncomputable section

variable {n : ℕ} {A : Set (Coord n)} {h : Coord n → ℝ}

private def formPairProjection :
    Mass A h × Energy A →L[ℝ] FormHilbert A h :=
  (formHilbertSubmodule A h).orthogonalProjectionOnto.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Mass A h) (Energy A)).symm.toContinuousLinearMap

private theorem formPairProjection_eq {v : Mass A h × Energy A} (hv : v ∈ formDomain A h) :
    WithLp.ofLp (formPairProjection v).val = v := by
  let z : FormHilbert A h := ⟨WithLp.toLp 2 v, (mem_formHilbertSubmodule _).mpr hv⟩
  have he : formPairProjection v = z :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
  rw [he]

private def formStiffness : FormHilbert A h →L[ℝ] FormHilbert A h →L[ℝ] ℝ :=
  (innerSL ℝ (E := Energy A)).bilinearComp (formGradient A h) (formGradient A h)

set_option maxHeartbeats 800000 in
private theorem projectedWeakHeatBalance {T : ℝ} (hT : 0 ≤ T) {f : Mass A h}
    {u : ℝ → Mass A h × Energy A} (hu : WeakHeat A h T f u) :
    let U : ℝ → FormHilbert A h := formPairProjection ∘ u
    IntervalIntegrable U volume 0 T ∧
    (∀ᵐ t ∂volume, t ∈ Icc 0 T → (u t).1 = formInclusion A h (U t)) ∧
    (∀ᵐ t ∂volume, t ∈ Icc 0 T → ∀ z,
      inner ℝ (formInclusion A h (U t)) (formInclusion A h z) +
        formStiffness (∫ s in 0..t, U s) z = inner ℝ f (formInclusion A h z)) := by
  rcases hu with ⟨_, _, huLp, huMem, hbal⟩
  let U : ℝ → FormHilbert A h := formPairProjection ∘ u
  have hUlp : MemLp U 2 (volume.restrict (Icc 0 T)) :=
    formPairProjection.comp_memLp' huLp
  have hUint : IntervalIntegrable U volume 0 T := by
    refine intervalIntegrable_iff_integrableOn_Icc_of_le hT |>.mpr ?_
    exact hUlp.integrable (by norm_num)
  rw [ae_restrict_iff' measurableSet_Icc] at huMem
  have hproj : ∀ᵐ t ∂volume, t ∈ Icc 0 T → WithLp.ofLp (U t).val = u t := by
    filter_upwards [huMem] with t ht htI
    exact formPairProjection_eq (ht htI)
  refine ⟨hUint, ?_, ?_⟩
  · filter_upwards [hproj] with t hp ht
    exact (congrArg Prod.fst (hp ht)).symm
  · filter_upwards [hproj] with t hp ht z
    have hJ : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    let B : FormHilbert A h →L[ℝ] ℝ := ((innerSL ℝ) (formGradient A h z)).comp (formGradient A h)
    have hLinear (v : FormHilbert A h) : formStiffness v z = B v := by
      change inner ℝ (formGradient A h v) (formGradient A h z) =
        inner ℝ (formGradient A h z) (formGradient A h v)
      exact real_inner_comm _ _
    have hInt : formStiffness (∫ s in 0..t, U s) z =
        ∫ s in 0..t, inner ℝ (u s).2 (formGradient A h z) := by
      rw [hLinear, ← B.intervalIntegral_comp_comm (hUint.mono_set hJ)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hproj] with s hps hs
      have hs' : s ∈ Icc 0 T := by
        rw [uIoc_of_le ht.1] at hs
        exact ⟨hs.1.le, hs.2.trans ht.2⟩
      change inner ℝ (formGradient A h z) (formGradient A h (U s)) =
        inner ℝ (u s).2 (formGradient A h z)
      have hsnd : formGradient A h (U s) = (u s).2 := congrArg Prod.snd (hps hs')
      rw [hsnd]
      exact real_inner_comm _ _
    have hfst : formInclusion A h (U t) = (u t).1 := congrArg Prod.fst (hp ht)
    let w := WithLp.ofLp z.val
    have hbal' := hbal t ht w ((mem_formHilbertSubmodule _).mp z.property)
    calc
      _ = inner ℝ (u t).1 (formInclusion A h z) +
          (∫ s in 0..t, inner ℝ (u s).2 (formGradient A h z)) :=
        congrArg₂ (· + ·) (congrArg (fun x => inner ℝ x (formInclusion A h z)) hfst) hInt
      _ = _ := hbal'

/-- The graph weak formulation determines the mass trace everywhere and the gradient almost everywhere. -/
theorem weakHeat_unique_of_closable {T : ℝ} (hT : 0 < T) {f : Mass A h}
    (hclosed : ∀ e : Energy A, (0, e) ∈ formDomain A h → e = 0)
    {u v : ℝ → Mass A h × Energy A}
    (hu : WeakHeat A h T f u) (hv : WeakHeat A h T f v) :
    (∀ t ∈ Icc 0 T, (u t).1 = (v t).1) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (u t).2 = (v t).2 := by
  obtain ⟨huInt, huTrace, huBal⟩ := projectedWeakHeatBalance hT.le hu
  obtain ⟨hvInt, hvTrace, hvBal⟩ := projectedWeakHeatBalance hT.le hv
  have hnonneg (z : FormHilbert A h) : 0 ≤ formStiffness z z := by
    change 0 ≤ inner ℝ (formGradient A h z) (formGradient A h z)
    exact real_inner_self_nonneg
  have he := Mo94416.integrated_weak_balance_unique (formInclusion A h)
    (formInclusion_injective hclosed) formStiffness hnonneg hT.le f _ _
    huInt hvInt huBal hvBal
  refine ⟨?_, ?_⟩
  · exact fun t ht => Mo94416.integrated_weak_trace_unique (formInclusion A h)
      (formInclusion_injective hclosed) formStiffness hnonneg hT f _ _ _ _ huInt hvInt
      hu.1 hv.1 huTrace hvTrace huBal hvBal ht
  · have hum := hu.2.2.2.1
    have hvm := hv.2.2.2.1
    rw [ae_restrict_iff' measurableSet_Icc] at hum hvm ⊢
    filter_upwards [he, hum, hvm] with t het hut hvt ht
    have hpu := congrArg Prod.snd (formPairProjection_eq (hut ht))
    have hpv := congrArg Prod.snd (formPairProjection_eq (hvt ht))
    rw [← hpu, ← hpv]
    exact congrArg (fun z : FormHilbert A h => (WithLp.ofLp z.val).2) (het ht)


end
end OMA.S_mo_94416

namespace OMA.S_mo_94416

open MeasureTheory Set
open scoped Interval

variable {n : ℕ} {A : Set (Coord n)} {h : Coord n → ℝ}

/-- The integrated trajectory of the real closed form gives a solution of the graph formulation. -/
theorem weakHeat_exists_of_form_lift {T : ℝ} {f : Mass A h}
    (U : ℝ → Mass A h) (L : ℝ → FormHilbert A h)
    (hU : ContinuousOn U (Icc 0 T)) (hU0 : U 0 = f)
    (hL : MemLp L 2 (volume.restrict (Icc 0 T)))
    (hUL : ∀ t > 0, U t = formInclusion A h (L t))
    (hEqu : ∀ t ∈ Icc 0 T, ∀ z : FormHilbert A h,
      inner ℝ (U t) (formInclusion A h z) +
        (∫ s in 0..t, inner ℝ (formGradient A h (L s)) (formGradient A h z)) =
        inner ℝ f (formInclusion A h z)) :
    ∃ u, WeakHeat A h T f u := by
  let u := fun t => (U t, formGradient A h (L t))
  have hpos : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < t := by
    have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 := by simp [ae_iff]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with t ht htI
    exact lt_of_le_of_ne htI.1 (Ne.symm ht)
  let pairs := (formInclusion A h).prod (formGradient A h)
  have heq : pairs ∘ L =ᵐ[volume.restrict (Icc 0 T)] u := by
    filter_upwards [hpos] with t ht
    exact Prod.ext (hUL t ht).symm rfl
  refine ⟨u, hU, hU0, (pairs.comp_memLp' hL).ae_eq heq, ?_, ?_⟩
  · filter_upwards [hpos] with t ht
    have hp : WithLp.ofLp (L t).val = u t := Prod.ext (hUL t ht).symm rfl
    rw [← hp]
    exact (mem_formHilbertSubmodule _).mp (L t).property
  · intro t ht v hv
    let z : FormHilbert A h := ⟨WithLp.toLp 2 v, (mem_formHilbertSubmodule _).mpr hv⟩
    exact hEqu t ht z


end OMA.S_mo_94416

/-! Bounded-resolvent heat calculus from the heat-content formalization. -/

namespace Mo94416.FormHeat

open Set Filter
open scoped Topology

/-- Exponential of the nonnegative generator variable x⁻¹−1, with the
factor x⁻ⁿ absorbed by the exponential at the spectral endpoint zero. -/
noncomputable def heatProfile (n : ℕ) (t x : ℝ) : ℝ :=
  if 0 < x then (x⁻¹)^n * Real.exp (t-t*x⁻¹) else 0

theorem heatProfile_nonneg (n : ℕ) (t x : ℝ) : 0 ≤ heatProfile n t x := by
  unfold heatProfile
  split
  · positivity
  · rfl

theorem heatProfile_bound_near_zero (n : ℕ) {u M t x : ℝ}
    (hu : 0<u) (hlu : u≤t) (htM : t≤M) :
    heatProfile n t x ≤ (Real.exp M * (n+1).factorial / u^(n+1)) * |x| := by
  by_cases hx : 0 < x
  · let y := x⁻¹
    have hy : 0<y := inv_pos.mpr hx
    have hExp : Real.exp (t-t*y) ≤ Real.exp (M-u*y) :=
      Real.exp_le_exp.mpr (sub_le_sub htM (mul_le_mul_of_nonneg_right hlu hy.le))
    have hFact : (0:ℝ)<(n+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hz : 0 < u^(n+1) := pow_pos hu _
    have hPow := Real.pow_div_factorial_le_exp (u*y) (mul_nonneg hu.le hy.le) (n+1)
    have hAux : y^n * Real.exp (-(u*y)) ≤ ((n+1).factorial:ℝ)/u^(n+1)*x := by
      have hm := mul_le_mul_of_nonneg_left hPow (Real.exp_pos (-(u*y))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      rw [mul_pow, pow_succ y] at hm
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hz).2
      have hEq : (Real.exp (-(u*y)) * (u^(n+1) * (y^n * y) / ((n+1).factorial:ℝ))) *
          (((n+1).factorial:ℝ)*x) = y^n * Real.exp (-(u*y)) * u^(n+1) := by
        dsimp only [y]
        field_simp [hx.ne', hFact.ne']
      rw [← hEq]
      exact mul_le_mul_of_nonneg_right hm (mul_nonneg hFact.le hx.le) |>.trans_eq (by ring)
    rw [heatProfile, if_pos hx, abs_of_pos hx]
    change y^n * Real.exp (t-t*y) ≤ _
    calc
      _ ≤ y^n * Real.exp (M-u*y) := mul_le_mul_of_nonneg_left hExp (pow_nonneg hy.le _)
      _ = Real.exp M * (y^n * Real.exp (-(u*y))) := by rw [Real.exp_sub, Real.exp_neg]; ring
      _ ≤ Real.exp M * (((n+1).factorial:ℝ)/u^(n+1)*x) := mul_le_mul_of_nonneg_left hAux (Real.exp_pos _).le
      _ = _ := by ring
  · rw [heatProfile, if_neg hx]
    positivity

theorem heatProfile_continuousAt (n : ℕ) {t x : ℝ} (ht : 0<t) :
    ContinuousAt (fun p : ℝ × ℝ => heatProfile n p.1 p.2) (t,x) := by
  by_cases hx : 0<x
  · have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), 0 < p.2 :=
      continuous_snd.continuousAt (x := (t,x)) (Ioi_mem_nhds hx)
    have hinv : ContinuousAt (fun p : ℝ × ℝ => p.2⁻¹) (t,x) :=
      continuous_snd.continuousAt.inv₀ hx.ne'
    have H : ContinuousAt (fun p : ℝ × ℝ => (p.2⁻¹)^n * Real.exp (p.1-p.1*p.2⁻¹)) (t,x) :=
      (hinv.pow _).mul ((continuous_fst.continuousAt.sub (continuous_fst.continuousAt.mul hinv)).rexp)
    have he : (fun p : ℝ × ℝ => (p.2⁻¹)^n * Real.exp (p.1-p.1*p.2⁻¹)) =ᶠ[𝓝 (t,x)]
        (fun p : ℝ × ℝ => heatProfile n p.1 p.2) :=
      hpos.mono fun p h => by simp [heatProfile,h]
    exact H.congr_of_eventuallyEq he.symm
  · rcases eq_or_lt_of_le (le_of_not_gt hx) with rfl | hx'
    · have h0 : heatProfile n t 0 = 0 := by simp [heatProfile]
      change Tendsto (fun p : ℝ×ℝ => heatProfile n p.1 p.2) (𝓝 (t,0)) (𝓝 (heatProfile n t 0))
      rw [h0]
      let C := Real.exp (t+1) * (n+1).factorial / (t/2)^(n+1)
      have hhi : Tendsto (fun p : ℝ × ℝ => C * |p.2|) (𝓝 (t,0)) (𝓝 0) := by
        have H : ContinuousAt (fun p : ℝ × ℝ => C * |p.2|) (t,0) :=
          (continuous_const.mul continuous_snd.abs).continuousAt
        simpa only [abs_zero, mul_zero] using H.tendsto
      apply squeeze_zero' (Eventually.of_forall fun p => heatProfile_nonneg n _ _) _ hhi
      have hlo : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), t/2 < p.1 :=
        continuous_fst.continuousAt (Ioi_mem_nhds (show t/2<t by linarith))
      have hup : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), p.1 < t+1 :=
        continuous_fst.continuousAt (Iio_mem_nhds (show t<t+1 by linarith))
      filter_upwards [hlo,hup] with p hp hq
      exact heatProfile_bound_near_zero n (half_pos ht) hp.le hq.le
    · have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), p.2 < 0 :=
        continuous_snd.continuousAt (Iio_mem_nhds hx')
      have hE : (fun p : ℝ × ℝ => heatProfile n p.1 p.2) =ᶠ[𝓝 (t,x)] fun _ => (0:ℝ) :=
        hn.mono fun _ h => by simp [heatProfile,not_lt_of_ge h.le]
      exact continuousAt_const.congr_of_eventuallyEq hE

theorem heatProfile_hasDerivAt (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => heatProfile n s x) (heatProfile n t x-heatProfile (n+1) t x) t := by
  by_cases hx : 0<x
  · have h : HasDerivAt (fun s : ℝ => s-s*x⁻¹) (1-x⁻¹) t := by
      have H := (hasDerivAt_id t).sub ((hasDerivAt_id t).mul_const x⁻¹)
      change HasDerivAt (fun s : ℝ => s-s*x⁻¹) (1-1*x⁻¹) t at H
      simpa only [one_mul] using H
    have H := h.exp.const_mul ((x⁻¹)^n)
    simp only [heatProfile, if_pos hx, pow_succ]
    have he : (x⁻¹)^n * (Real.exp (t - t * x⁻¹) * (1 - x⁻¹)) =
        (x⁻¹)^n * Real.exp (t - t * x⁻¹) - ((x⁻¹)^n * x⁻¹) * Real.exp (t - t * x⁻¹) := by
      ring
    rw [he] at H
    exact H
  · simpa only [heatProfile,if_neg hx,sub_zero] using hasDerivAt_const t (0:ℝ)

theorem heatProfile_smul_input (n : ℕ) (t x : ℝ) :
    x*heatProfile (n+1) t x = heatProfile n t x := by
  by_cases hx : 0 < x
  · simp only [heatProfile, if_pos hx, pow_succ]
    field_simp
  · simp only [heatProfile, if_neg hx, mul_zero]

theorem heatProfile_mul (n m : ℕ) (t s x : ℝ) :
    heatProfile n t x * heatProfile m s x = heatProfile (n+m) (t+s) x := by
  by_cases hx : 0<x
  · simp only [heatProfile, if_pos hx, pow_add]
    rw [show t+s-(t+s)*x⁻¹ = (t-t*x⁻¹)+(s-s*x⁻¹) by ring, Real.exp_add]
    ring
  · simp only [heatProfile, if_neg hx, mul_zero]

theorem heatProfile_zero_le_one {t x : ℝ} (ht : 0≤t) (hx : x≤1) :
    heatProfile 0 t x ≤ 1 := by
  by_cases h : 0<x
  · simp only [heatProfile, if_pos h, pow_zero, one_mul]
    have hz : 1≤x⁻¹ := by rwa [one_le_inv₀ h]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_mul_of_one_le_right ht hz))
  · simp [heatProfile,h]

theorem heatProfile_at_one (n : ℕ) (t : ℝ) : heatProfile n t 1 = 1 := by simp [heatProfile]


end Mo94416.FormHeat

namespace Mo94416.FormHeat

open Set Filter MeasureTheory
open scoped Topology

/-- The scalar spectral multiplier as a continuous function of the
resolvent eigenvalue. We use it at strictly positive heat times. -/
noncomputable def heatCurve (n : ℕ) (t : ℝ) : C(unitInterval,ℝ) :=
  if ht : 0<t then
    ⟨fun x => heatProfile n t x, by
      let g : unitInterval → ℝ × ℝ := fun x => (t, (x:ℝ))
      have hg : Continuous g := continuous_const.prodMk continuous_subtype_val
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (heatProfile_continuousAt n ht (x := (x:ℝ))).comp (f := g) (x := x) hg.continuousAt⟩
  else 0

theorem heatCurve_apply (n : ℕ) {t : ℝ} (ht : 0<t) (x : unitInterval) :
    heatCurve n t x = heatProfile n t x := by simp [heatCurve, ht]

theorem heatCurve_continuousOn (n : ℕ) : ContinuousOn (heatCurve n) (Ioi 0) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  intro p hp
  have ht : 0<p.1 := hp.1
  have hc : Continuous (fun q : ℝ × unitInterval => (q.1,(q.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have H : ContinuousAt (fun q : ℝ × unitInterval => heatProfile n q.1 (q.2:ℝ)) p :=
    (heatProfile_continuousAt n (x := (p.2:ℝ)) ht).comp
      (f := fun q : ℝ × unitInterval => (q.1,(q.2:ℝ))) (x := p) hc.continuousAt
  have he : (fun q : ℝ × unitInterval => heatCurve n q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × unitInterval => heatProfile n q.1 (q.2:ℝ)) := by
    filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds ht)] with q hq
    exact heatCurve_apply n hq q.2
  exact (H.congr_of_eventuallyEq he).continuousWithinAt

/-- Differentiating the positive-time multiplier in the uniform norm,
including at spectral values approaching zero. -/
theorem heatCurve_hasDerivAt (n : ℕ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (heatCurve n) (heatCurve n t-heatCurve (n+1) t) t := by
  let D : ℝ → C(unitInterval,ℝ) := fun s => heatCurve n s-heatCurve (n+1) s
  let a := t/2
  have ha : 0<a := half_pos ht
  have hD : ContinuousOn D (Ioi 0) := (heatCurve_continuousOn n).sub (heatCurve_continuousOn (n+1))
  have hI (s : ℝ) (hs : 0<s) : IntervalIntegrable D volume a s := by
    have hsub : uIcc a s ⊆ Ioi 0 := fun x hx => (lt_min ha hs).trans_le hx.1
    exact (hD.mono hsub).intervalIntegrable
  have hInt : HasDerivAt (fun s => ∫ u in a..s, D u) (D t) t :=
    intervalIntegral.integral_hasDerivAt_right (hI t ht)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hD t ht) (hD.continuousAt (Ioi_mem_nhds ht))
  refine (hInt.const_add (heatCurve n a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  ext x
  have he : (∫ u in a..s, D u) x = ∫ u in a..s, D u x :=
    ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (hI s hs)).symm
  have heval : (∫ u in a..s, D u x) = heatProfile n s x-heatProfile n a x := by
    have hdiff : ∀ u ∈ uIcc a s, HasDerivAt (fun q => heatProfile n q x) (D u x) u := by
      intro u hu
      have hp : 0<u := (lt_min ha hs).trans_le hu.1
      change HasDerivAt _ (heatCurve n u x-heatCurve (n+1) u x) u
      rw [heatCurve_apply n hp, heatCurve_apply (n+1) hp]
      exact heatProfile_hasDerivAt n u x
    have hL : IntervalIntegrable (fun u => D u x) volume a s := by
      change IntervalIntegrable (fun u => ContinuousMap.evalCLM ℝ x (D u)) volume a s
      constructor
      · change Integrable _ (volume.restrict (Ioc a s))
        exact (ContinuousMap.evalCLM ℝ x).integrable_comp (hI s hs).1
      · change Integrable _ (volume.restrict (Ioc s a))
        exact (ContinuousMap.evalCLM ℝ x).integrable_comp (hI s hs).2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hL
  change heatCurve n s x = heatCurve n a x + (∫ u in a..s, D u) x
  rw [he,heval,heatCurve_apply n hs,heatCurve_apply n ha]
  ring

/-- Multiplication by the resolvent eigenvalue removes one smoothing
factor. -/
theorem heatCurve_mul_id (n : ℕ) {t : ℝ} (ht : 0<t) :
    ((ContinuousMap.id ℝ).restrict unitInterval) * heatCurve (n+1) t = heatCurve n t := by
  ext x
  change (x:ℝ)*heatCurve (n+1) t x = heatCurve n t x
  rw [heatCurve_apply (n+1) ht,heatCurve_apply n ht,heatProfile_smul_input]

theorem heatCurve_mul (n m : ℕ) {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    heatCurve n t * heatCurve m s = heatCurve (n+m) (t+s) := by
  ext x
  change heatCurve n t x * heatCurve m s x = heatCurve (n+m) (t+s) x
  rw [heatCurve_apply n ht, heatCurve_apply m hs, heatCurve_apply _ (add_pos ht hs), heatProfile_mul]

theorem norm_heatCurve_zero_le_one {t : ℝ} (ht : 0<t) : ‖heatCurve 0 t‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ)≤1)).mpr
  intro x
  rw [heatCurve_apply 0 ht, Real.norm_eq_abs, abs_of_nonneg (heatProfile_nonneg 0 t x)]
  exact heatProfile_zero_le_one ht.le x.2.2

end Mo94416.FormHeat

namespace Mo94416.FormHeat

open Set Filter
open scoped Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The bounded form-space representative of the resolvent variable. -/
noncomputable def formResolvent (i : V →L[ℂ] H) : V →L[ℂ] V := i.adjoint ∘L i

theorem formResolvent_positive (i : V →L[ℂ] H) : (formResolvent i).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self i

private theorem formResolvent_spectrum_subset (i : V →L[ℂ] H) (hi : ‖i‖≤1) :
    spectrum ℝ (formResolvent i) ⊆ unitInterval := by
  rcases subsingleton_or_nontrivial V with hV|hV
  · rw [spectrum.of_subsingleton]
    exact empty_subset _
  have hn : ‖formResolvent i‖≤1 := by
    unfold formResolvent
    rw [ContinuousLinearMap.norm_adjoint_comp_self]
    simpa only [one_mul] using mul_le_mul hi hi (norm_nonneg i) zero_le_one
  intro x hx
  have hp : 0≤x :=
    (SpectrumRestricts.nnreal_iff.mp (formResolvent_positive i).spectrumRestricts) x hx
  have h := (spectrum.norm_le_norm_of_mem hx).trans hn
  rw [Real.norm_eq_abs, abs_of_nonneg hp] at h
  exact ⟨hp,h⟩

/-- Continuous functional calculus of the graph resolvent on the common
compact spectral interval. No unbounded spectral-theorem input is needed. -/
noncomputable def formCalc (i : V →L[ℂ] H) (hi : ‖i‖≤1) :
    C(unitInterval,ℝ) →⋆ₐ[ℝ] (V →L[ℂ] V) :=
  cfcHomSuperset (formResolvent_positive i).isSelfAdjoint (formResolvent_spectrum_subset i hi)

theorem formCalc_value (i : V →L[ℂ] H) (hi : ‖i‖≤1) :
    formCalc i hi ((ContinuousMap.id ℝ).restrict unitInterval) = formResolvent i :=
  cfcHomSuperset_id _ _

theorem formCalc_selfAdj (i : V →L[ℂ] H) (hi : ‖i‖≤1) (f : C(unitInterval,ℝ)) :
    (formCalc i hi f).adjoint = formCalc i hi f := by
  change star (formCalc i hi f) = _
  rw [← map_star]
  congr 1

noncomputable def formCalcLinear (i : V →L[ℂ] H) (hi : ‖i‖≤1) :
    C(unitInterval,ℝ) →L[ℝ] (V →L[ℂ] V) :=
  ⟨(formCalc i hi).toAlgHom.toLinearMap, cfcHomSuperset_continuous _ _⟩

private theorem formCalc_cont (i : V →L[ℂ] H) (hi : ‖i‖≤1) :
    Continuous (formCalc i hi) :=
  (formCalcLinear i hi).continuous

/-- Positive time maps a bulk state into the form space. -/
noncomputable def formHeatLift (i : V →L[ℂ] H) (hi : ‖i‖≤1) (t : ℝ) : H →L[ℂ] V :=
  (formCalc i hi (heatCurve 1 t)) ∘L i.adjoint

/-- The heat family in the bulk. The value at zero is the identity. -/
noncomputable def formHeatSemigroup (i : V →L[ℂ] H) (hi : ‖i‖≤1) (t : ℝ) : H →L[ℂ] H :=
  if 0<t then i ∘L formHeatLift i hi t else 1

theorem formHeatSemigroup_zero (i : V →L[ℂ] H) (hi : ‖i‖≤1) :
    formHeatSemigroup i hi 0 = 1 := by simp [formHeatSemigroup]

theorem formHeatSemigroup_eq_lift (i : V →L[ℂ] H) (hi : ‖i‖≤1) {t : ℝ} (ht : 0<t) :
    formHeatSemigroup i hi t = i ∘L formHeatLift i hi t := by simp [formHeatSemigroup,ht]

/-- For a form-domain state the lift agrees with the heat multiplier on the
bounded form-space operator. -/
theorem formHeatLift_comp_inclusion (i : V →L[ℂ] H) (hi : ‖i‖≤1) {t : ℝ} (ht : 0<t) :
    formHeatLift i hi t ∘L i = formCalc i hi (heatCurve 0 t) := by
  unfold formHeatLift
  rw [ContinuousLinearMap.comp_assoc]
  change formCalc i hi (heatCurve 1 t) * formResolvent i = _
  rw [← formCalc_value i hi, ← map_mul, mul_comm, heatCurve_mul_id 0 ht]

theorem formHeatLift_semigroup (i : V →L[ℂ] H) (hi : ‖i‖≤1)
    {r s : ℝ} (hr : 0<r) (hs : 0≤s) :
    formHeatLift i hi (r+s) = formHeatLift i hi r ∘L formHeatSemigroup i hi s := by
  rcases eq_or_lt_of_le hs with rfl|hp
  · simp [formHeatSemigroup, ContinuousLinearMap.one_def]
  rw [formHeatSemigroup_eq_lift i hi hp, ← ContinuousLinearMap.comp_assoc,
    formHeatLift_comp_inclusion i hi hr]
  unfold formHeatLift
  rw [← ContinuousLinearMap.comp_assoc]
  change (formCalc i hi (heatCurve 1 (r+s))) ∘L i.adjoint =
    (formCalc i hi (heatCurve 0 r) * formCalc i hi (heatCurve 1 s)) ∘L i.adjoint
  rw [← map_mul, heatCurve_mul 0 1 hr hp, zero_add]

theorem formHeatSemigroup_mul (i : V →L[ℂ] H) (hi : ‖i‖≤1)
    {r s : ℝ} (hr : 0≤r) (hs : 0≤s) :
    formHeatSemigroup i hi (r+s) = formHeatSemigroup i hi r ∘L formHeatSemigroup i hi s := by
  rcases eq_or_lt_of_le hr with rfl|hp
  · simp [formHeatSemigroup_zero, ContinuousLinearMap.one_def]
  rw [formHeatSemigroup_eq_lift i hi (add_pos_of_pos_of_nonneg hp hs),
    formHeatSemigroup_eq_lift i hi hp, formHeatLift_semigroup i hi hp hs,
    ContinuousLinearMap.comp_assoc]

theorem formHeatSemigroup_selfAdjoint (i : V →L[ℂ] H) (hi : ‖i‖≤1) (t : ℝ) :
    (formHeatSemigroup i hi t).adjoint = formHeatSemigroup i hi t := by
  by_cases ht : 0<t
  · rw [formHeatSemigroup_eq_lift i hi ht]
    unfold formHeatLift
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint,formCalc_selfAdj,ContinuousLinearMap.comp_assoc]
  · simp [formHeatSemigroup,ht, ContinuousLinearMap.adjoint_one]

theorem formHeatLift_continuousOn (i : V →L[ℂ] H) (hi : ‖i‖≤1) :
    ContinuousOn (formHeatLift i hi) (Ioi 0) :=
  ((formCalc_cont i hi).comp_continuousOn (heatCurve_continuousOn 1)).clm_comp continuousOn_const

/-- Positive-time bulk velocity obtained by differentiating the spectral
multiplier in the form space before applying the inclusion. -/
noncomputable def formHeatVelocity (i : V →L[ℂ] H) (hi : ‖i‖≤1) (t : ℝ) : H →L[ℂ] H :=
  i ∘L (formCalc i hi (heatCurve 1 t-heatCurve 2 t)) ∘L i.adjoint

theorem formHeatLift_hasDerivAt (i : V →L[ℂ] H) (hi : ‖i‖≤1) {t : ℝ} (ht : 0<t)
    (f : H) :
    HasDerivAt (fun s => i (formHeatLift i hi s f)) (formHeatVelocity i hi t f) t := by
  let L : C(unitInterval,ℝ) →L[ℝ] H :=
    (i.restrictScalars ℝ).comp
      (((ContinuousLinearMap.apply ℂ V (i.adjoint f)).restrictScalars ℝ).comp (formCalcLinear i hi))
  exact L.hasFDerivAt.comp_hasDerivAt t (heatCurve_hasDerivAt 1 ht)

/-- The abstract weak Neumann equation for the energy on a graph Hilbert
space, whose inner product is the bulk inner product plus form energy. -/
theorem formHeat_weak (i : V →L[ℂ] H) (hi : ‖i‖≤1) {t : ℝ} (ht : 0<t) (f : H) (v : V) :
    inner ℂ (formHeatVelocity i hi t f) (i v) =
      -(inner ℂ (formHeatLift i hi t f) v - inner ℂ (i (formHeatLift i hi t f)) (i v)) := by
  have he : i.adjoint (formHeatVelocity i hi t f) =
      i.adjoint (i (formHeatLift i hi t f)) - formHeatLift i hi t f := by
    change (formResolvent i * formCalc i hi (heatCurve 1 t-heatCurve 2 t)) (i.adjoint f) =
      (formResolvent i * formCalc i hi (heatCurve 1 t) - formCalc i hi (heatCurve 1 t)) (i.adjoint f)
    rw [← formCalc_value i hi, ← map_mul, mul_sub, heatCurve_mul_id 0 ht, heatCurve_mul_id 1 ht,
      ← map_mul, heatCurve_mul_id 0 ht, map_sub]
  rw [← ContinuousLinearMap.adjoint_inner_left,he,inner_sub_left,ContinuousLinearMap.adjoint_inner_left]
  ring


theorem norm_formCalc_le (i : V →L[ℂ] H) (hi : ‖i‖≤1) (f : C(unitInterval,ℝ)) :
    ‖formCalc i hi f‖ ≤ ‖f‖ := by
  let σ := spectrum ℝ (formResolvent i)
  let j : C(σ,unitInterval) := ⟨fun x => ⟨x,(formResolvent_spectrum_subset i hi) x.2⟩,
    continuous_id.subtype_map (formResolvent_spectrum_subset i hi)⟩
  change ‖cfcHom (formResolvent_positive i).isSelfAdjoint (f.comp j)‖ ≤ ‖f‖
  rw [norm_cfcHom _ _ (formResolvent_positive i).isSelfAdjoint]
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun x => f.norm_coe_le_norm (j x))

/-- The initial resolvent suppresses the possible lack of operator-norm
continuity at zero. -/
private theorem norm_heatCurve_initial_defect {t : ℝ} (ht : 0<t) :
    ‖(heatCurve 0 t - 1)*((ContinuousMap.id ℝ).restrict unitInterval)‖ ≤ t := by
  apply (ContinuousMap.norm_le _ ht.le).mpr
  intro x
  change ‖(heatCurve 0 t x-1)*(x:ℝ)‖ ≤ t
  rw [heatCurve_apply 0 ht, Real.norm_eq_abs]
  have hp := heatProfile_zero_le_one ht.le x.2.2
  have hx := x.2.1
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hx)]
  by_cases hn : 0<(x:ℝ)
  · have h := Real.add_one_le_exp (t-t*(x:ℝ)⁻¹)
    have hq : 1-heatProfile 0 t x ≤ t*((x:ℝ)⁻¹-1) := by
      simp only [heatProfile, if_pos hn, pow_zero, one_mul]
      linarith
    calc
      _ = (1-heatProfile 0 t x)*(x:ℝ) := by ring
      _ ≤ (t*((x:ℝ)⁻¹-1))*(x:ℝ) := mul_le_mul_of_nonneg_right hq hx
      _ = t*(1-(x:ℝ)) := by field_simp
      _ ≤ t := by linarith [mul_nonneg ht.le hx]
  · have h0 : (x:ℝ)=0 := le_antisymm (le_of_not_gt hn) hx
    rw [h0, mul_zero]
    simpa only [neg_zero] using ht.le

private theorem formResolvent_denseRange (i : V →L[ℂ] H) (hi : Function.Injective i) :
    DenseRange (formResolvent i) := by
  let R := formResolvent i
  have hk : R.ker=⊥ := (ContinuousLinearMap.ker_adjoint_comp_self _).trans (LinearMap.ker_eq_bot.mpr hi)
  have ha : R.adjoint=R := (ContinuousLinearMap.isSelfAdjoint_iff').mp (formResolvent_positive i).isSelfAdjoint
  have h := R.orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top, ha] at h
  change Dense (Set.range ((R : V →ₗ[ℂ] V) : V → V))
  rw [← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact h.symm

/-- The form-domain initial value is attained in the form norm. -/
theorem formHeatLift_tendsto_zero (i : V →L[ℂ] H) (hi : ‖i‖≤1)
    (hinj : Function.Injective i) (v : V) :
    Tendsto (fun t : ℝ => formHeatLift i hi t (i v)) (𝓝[>] 0) (𝓝 v) := by
  let R := formResolvent i
  let T : ℝ → V →L[ℂ] V := fun t => formCalc i hi (heatCurve 0 t)
  have hnT {t : ℝ} (ht : 0<t) : ‖T t‖≤1 :=
    (norm_formCalc_le i hi _).trans (norm_heatCurve_zero_le_one ht)
  have hRt {t : ℝ} (ht : 0<t) : ‖(T t-1)*R‖≤t := by
    unfold T R
    rw [← formCalc_value i hi, ← map_one (formCalc i hi), ← map_sub, ← map_mul]
    exact (norm_formCalc_le i hi _).trans (norm_heatCurve_initial_defect ht)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z,hz⟩ := Metric.denseRange_iff.mp (formResolvent_denseRange i hinj) v (ε/4) (by positivity)
  have hz' : ‖v-R z‖ < ε/4 := by simpa only [dist_eq_norm] using hz
  let δ := ε/(2*(‖z‖+1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht hδt
  have ht' : 0<t := ht
  have hw : ‖T t (v-R z)‖ ≤ ‖v-R z‖ := by
    calc
      _ ≤ ‖T t‖*‖v-R z‖ := (T t).le_opNorm _
      _ ≤ 1*‖v-R z‖ := mul_le_mul_of_nonneg_right (hnT ht') (norm_nonneg _)
      _ = _ := one_mul _
  have hstep : ‖((T t-1)*R) z‖ ≤ t*‖z‖ :=
    (((T t-1)*R).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hRt ht') (norm_nonneg _))
  have hδstep : t*‖z‖ < ε/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht'.le)
    have H := (lt_div_iff₀ (show 0 < 2*(‖z‖+1) by positivity)).mp (show t<δ from hδt)
    linarith only [H]
  have hheat : formHeatLift i hi t (i v) = T t v :=
    DFunLike.congr_fun (formHeatLift_comp_inclusion i hi ht') v
  rw [dist_eq_norm,hheat]
  calc
    _ = ‖(T t (v-R z) + ((T t-1)*R) z) - (v-R z)‖ := by
      congr 1
      change T t v-v = T t (v-R z) + (T t (R z)-R z) - (v-R z)
      rw [map_sub]
      abel
    _ ≤ (‖T t (v-R z)‖+‖((T t-1)*R) z‖)+‖v-R z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith only [hw,hz',hstep,hδstep]

/-- The form heat semigroup is contractive in the bulk. -/
theorem norm_formHeatSemigroup_le_one (i : V →L[ℂ] H) (hi : ‖i‖≤1) (t : ℝ) :
    ‖formHeatSemigroup i hi t‖≤1 := by
  by_cases ht : 0<t
  · let f : C(unitInterval,ℝ) := ⟨fun x => Real.sqrt (heatCurve 1 t x),
      Real.continuous_sqrt.comp (heatCurve 1 t).continuous⟩
    have hf : f*f = heatCurve 1 t := by
      ext x
      change Real.sqrt (heatCurve 1 t x)*Real.sqrt (heatCurve 1 t x) = _
      rw [heatCurve_apply 1 ht]
      exact Real.mul_self_sqrt (heatProfile_nonneg _ _ _)
    let B := formCalc i hi f ∘L i.adjoint
    have hBa : B.adjoint = i ∘L formCalc i hi f := by
      dsimp only [B]
      rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,formCalc_selfAdj]
    have hs : B.adjoint ∘L B = formHeatSemigroup i hi t := by
      unfold B
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, formCalc_selfAdj,
        ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (formCalc i hi f),
        formHeatSemigroup_eq_lift i hi ht, formHeatLift]
      change i ∘L (formCalc i hi f * formCalc i hi f) ∘L i.adjoint = _
      rw [← map_mul,hf]
    have hR : B ∘L B.adjoint = formCalc i hi (heatCurve 0 t) := by
      rw [hBa]
      unfold B
      change formCalc i hi f * formResolvent i * formCalc i hi f = _
      rw [← formCalc_value i hi, ← map_mul, ← map_mul]
      congr 1
      rw [mul_comm f _, mul_assoc,hf,heatCurve_mul_id 0 ht]
    rw [← hs,ContinuousLinearMap.norm_adjoint_comp_self,
      ← LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint) B,
      ← ContinuousLinearMap.norm_adjoint_comp_self,ContinuousLinearMap.adjoint_adjoint,hR]
    exact (norm_formCalc_le i hi _).trans (norm_heatCurve_zero_le_one ht)
  · simpa [formHeatSemigroup,ht,ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ H‖≤1)

/-- Continuity at time zero in the bulk follows from density of the
form domain and contractivity. -/
theorem formHeatSemigroup_tendsto_zero (i : V →L[ℂ] H) (hi : ‖i‖≤1)
    (hinj : Function.Injective i) (hdense : DenseRange i) (f : H) :
    Tendsto (fun t : ℝ => formHeatSemigroup i hi t f) (𝓝[>] 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v,hv⟩ := Metric.denseRange_iff.mp hdense f (ε/3) (by positivity)
  have hlim : Tendsto (fun t : ℝ => formHeatSemigroup i hi t (i v)) (𝓝[>] 0) (𝓝 (i v)) := by
    refine (i.continuous.continuousAt.tendsto.comp (formHeatLift_tendsto_zero i hi hinj v)).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
    rw [formHeatSemigroup_eq_lift i hi ht]
    rfl
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/3) (by positivity)] with t ht
  let A := formHeatSemigroup i hi t
  rw [dist_eq_norm] at hv ht ⊢
  have hbound : ‖A (f-i v)‖ ≤ ‖f-i v‖ := by
    calc
      _ ≤ ‖A‖*‖f-i v‖ := A.le_opNorm _
      _ ≤ 1*‖f-i v‖ := mul_le_mul_of_nonneg_right (norm_formHeatSemigroup_le_one i hi t) (norm_nonneg _)
      _ = _ := one_mul _
  change ‖A f-f‖ < ε
  calc
    _ = ‖A (f-i v) + (A (i v)-i v) - (f-i v)‖ := by
      congr 1
      rw [map_sub]
      abel
    _ ≤ (‖A (f-i v)‖+‖A (i v)-i v‖)+‖f-i v‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by change ‖A (i v)-i v‖<ε/3 at ht; linarith only [hbound,hv,ht]

end Mo94416.FormHeat

/-! Extend the positive-time variational equation to the initial time. -/

namespace Mo94416.HeatTimeBridge

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology

/-- Uniform local square-integral bounds on (0,T] give a square-integrable trajectory
on the entire time interval. -/
theorem memLp_two_of_positive_time_bound
    {V : Type*} [NormedAddCommGroup V] {T B : ℝ} (hT : 0 < T)
    {g : ℝ → V} (hg : ContinuousOn g (Ioi 0))
    (hB : ∀ a, 0 < a → a ≤ T → (∫ t in a..T, ‖g t‖ ^ 2) ≤ B) :
    MemLp g 2 (volume.restrict (Icc 0 T)) := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hgMeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 T)) :=
    (hg.mono (fun _ (hx : _ ∈ Ioc (0 : ℝ) T) => hx.1)).aestronglyMeasurable measurableSet_Ioc
  apply (memLp_two_iff_integrable_sq_norm hgMeas).mpr
  let a : ℕ → ℝ := fun n => T / (n + 1)
  have ha (n : ℕ) : 0 < a n := div_pos hT (by positivity)
  have haT (n : ℕ) : a n ≤ T := div_le_self hT.le (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  let s : ℕ → Set ℝ := fun n => Icc (a n) T
  have hs : Monotone s := by
    intro n m hnm t ht
    refine ⟨le_trans ?_ ht.1, ht.2⟩
    exact div_le_div_of_nonneg_left hT.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hsSub (n : ℕ) : s n ⊆ Ioc 0 T :=
    fun t ht => ⟨(ha n).trans_le ht.1, ht.2⟩
  have hsCov (t : ℝ) (ht : t ∈ Ioc 0 T) : ∃ n, t ∈ s n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T / t)
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have H := (div_lt_iff₀ ht.1).mp hn
    refine ⟨n, (div_le_iff₀ hden).mpr ?_, ht.2⟩
    nlinarith [ht.1]
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖g t‖ ^ 2)
  have hF : AEMeasurable F (volume.restrict (Ioc 0 T)) :=
    (hgMeas.norm.pow 2).aemeasurable.ennreal_ofReal
  have hM : (∫⁻ t in Ioc 0 T, F t) ≤ ENNReal.ofReal B := by
    have hid : (∫⁻ t in Ioc 0 T, F t) =
        ∫⁻ t in Ioc 0 T, ⨆ n, (s n).indicator F t := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      obtain ⟨n, hn⟩ := hsCov t ht
      exact le_antisymm (by simpa only [indicator_of_mem hn] using
        (le_iSup (fun k => (s k).indicator F t) n))
        (iSup_le (fun k => indicator_le_self' (fun _ _ => bot_le) t))
    rw [hid, lintegral_iSup' (fun n => hF.indicator measurableSet_Icc)
      (Eventually.of_forall (fun t n m hnm => indicator_le_indicator_of_subset
        (hs hnm) (fun _ => bot_le) t))]
    refine iSup_le (fun n => ?_)
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (hsSub n)]
    have hi : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume (a n) T :=
      ((hg.norm.pow 2).mono (by
        rw [uIcc_of_le (haT n)]
        exact fun t ht => (ha n).trans_le ht.1)).intervalIntegrable
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le (haT n)).mp hi
    have hNN : ∀ᵐ t ∂volume.restrict (s n), 0 ≤ ‖g t‖ ^ 2 :=
      Eventually.of_forall (fun _ => sq_nonneg _)
    change (∫⁻ t : ℝ, ENNReal.ofReal (‖g t‖ ^ 2) ∂volume.restrict (Icc (a n) T)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi' hNN,
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le (haT n)]
    exact ENNReal.ofReal_le_ofReal (hB _ (ha n) (haT n))
  exact ⟨hgMeas.norm.pow 2, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))]
    exact hM.trans_lt ENNReal.ofReal_lt_top⟩

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V H E : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [NormedSpace ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Initial-time energy control and integral formulation for a smooth positive-time
form trajectory. The inclusion and energy map split the form norm. -/
theorem integrated_balance_of_positive_time
    (i : V →L[𝕜] H) (k : V →L[𝕜] E)
    (hNorm : ∀ v, ‖v‖ ^ 2 = ‖i v‖ ^ 2 + ‖k v‖ ^ 2)
    {T : ℝ} (hT : 0 < T) {f : H} {U : ℝ → H} {L : ℝ → V} {D : ℝ → H}
    (hU : ContinuousOn U (Icc 0 T)) (hU0 : U 0 = f)
    (hL : ContinuousOn L (Ioi 0))
    (hLift : ∀ t > 0, U t = i (L t))
    (hBound : ∀ t > 0, ‖U t‖ ≤ ‖f‖)
    (hDer : ∀ t > 0, HasDerivAt U (D t) t)
    (hWeak : ∀ t > 0, ∀ v : V,
       inner 𝕜 (D t) (i v) = -inner 𝕜 (k (L t)) (k v)) :
    MemLp L 2 (volume.restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, ∀ v : V,
      inner 𝕜 (U t) (i v) + (∫ s in 0..t, inner 𝕜 (k (L s)) (k v)) =
        inner 𝕜 f (i v) := by
  have hKL : ContinuousOn (fun s => k (L s)) (Ioi 0) := k.continuous.comp_continuousOn hL
  have hDsq (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => ‖U t‖ ^ 2) (-2 * ‖k (L s)‖ ^ 2) s := by
    have hd0 := HasDerivAt.inner 𝕜 (hDer s hs) (hDer s hs)
    have hd := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt s hd0
    have hRe (z : 𝕜) : RCLike.re (-z) = -RCLike.re z :=
      map_neg (RCLike.reCLM (K := 𝕜)) z
    rw [map_add] at hd
    simp only [Function.comp_def, RCLike.reCLM_apply, ← norm_sq_eq_re_inner] at hd
    rw [inner_re_symm (U s) (D s), hLift s hs, hWeak s hs (L s),
      hRe, ← norm_sq_eq_re_inner] at hd
    have he : -‖k (L s)‖ ^ 2 + -‖k (L s)‖ ^ 2 = -2 * ‖k (L s)‖ ^ 2 := by ring
    rw [he] at hd
    exact hd
  have hInt : MemLp L 2 (volume.restrict (Icc 0 T)) := by
    apply memLp_two_of_positive_time_bound hT hL (B := T * ‖f‖ ^ 2 + ‖f‖ ^ 2 / 2)
    intro a ha haT
    have hSub : uIcc a T ⊆ Ioi 0 := by
      rw [uIcc_of_le haT]
      exact fun _ ht => ha.trans_le ht.1
    have hDInt : IntervalIntegrable (fun s => -2 * ‖k (L s)‖ ^ 2) volume a T :=
      ((continuousOn_const.mul (hKL.norm.pow 2)).mono hSub).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hDsq s (hSub hs)) hDInt
    rw [intervalIntegral.integral_const_mul] at hFTC
    have hSqU : IntervalIntegrable (fun s => ‖U s‖ ^ 2) volume a T := by
      apply (hU.norm.pow 2).mono ?_ |>.intervalIntegrable
      rw [uIcc_of_le haT]
      exact fun _ ht => ⟨ha.le.trans ht.1, ht.2⟩
    have hSqK : IntervalIntegrable (fun s => ‖k (L s)‖ ^ 2) volume a T :=
      ((hKL.norm.pow 2).mono hSub).intervalIntegrable
    have hEq : (∫ s in a..T, ‖L s‖ ^ 2) =
        (∫ s in a..T, ‖U s‖ ^ 2) + (∫ s in a..T, ‖k (L s)‖ ^ 2) := by
      rw [← intervalIntegral.integral_add hSqU hSqK]
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [hNorm, hLift s (hSub hs)]
    have hBU : (∫ s in a..T, ‖U s‖ ^ 2) ≤ T * ‖f‖ ^ 2 := by
      have h := intervalIntegral.integral_mono_on haT hSqU intervalIntegrable_const
        (fun s hs => pow_le_pow_left₀ (norm_nonneg _) (hBound s (ha.trans_le hs.1)) 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) (sq_nonneg _))
    have haB : ‖U a‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hBound a ha) 2
    rw [hEq]
    linarith [sq_nonneg ‖U T‖]
  refine ⟨hInt, ?_⟩
  intro t ht v
  let F : ℝ → 𝕜 := fun s => inner 𝕜 (k (L s)) (k v)
  have hF : ContinuousOn F (Ioi 0) := hKL.inner continuousOn_const
  have hFi : IntegrableOn F (Icc 0 T) := by
    exact MemLp.integrable (by norm_num) ((k.comp_memLp' hInt).inner_const (k v))
  let P : ℝ → 𝕜 := fun s => inner 𝕜 (U s) (i v) + ∫ r in 0..s, F r
  have hPC : ContinuousOn P (Icc 0 T) := by
    have hint : IntegrableOn F (uIcc 0 T) := by simpa [uIcc_of_le hT.le] using hFi
    exact (hU.inner continuousOn_const).add (by
      simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval hint)
  have hPD (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt P 0 s := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le).mpr
      (hFi.mono_set (Icc_subset_Icc_right hs.2.le))
    have hdF := intervalIntegral.integral_hasDerivAt_right hi
      (hF.stronglyMeasurableAtFilter isOpen_Ioi s hs.1)
      (hF.continuousAt (Ioi_mem_nhds hs.1))
    have hd0 := HasDerivAt.inner 𝕜 (hDer s hs.1) (hasDerivAt_const s (i v))
    simp only [inner_zero_right, zero_add] at hd0
    have hd := hd0.add hdF
    rw [hWeak s hs.1, show F s = inner 𝕜 (k (L s)) (k v) from rfl, neg_add_cancel] at hd
    exact hd
  have hEq : ∀ s ∈ Ioo (0 : ℝ) T, ∀ r ∈ Ioo (0 : ℝ) T, P s = P r :=
    fun s hs r hr => isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 T).isPreconnected
      (fun s hs => (hPD s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hPD s hs).deriv) hs hr
  have hMid : T/2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hPall : EqOn P (fun _ => P (T/2)) (Icc 0 T) := by
    have hin : EqOn P (fun _ => P (T/2)) (Ioo 0 T) := fun s hs => hEq s hs _ hMid
    exact hin.of_subset_closure hPC continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
  calc
    _ = P t := rfl
    _ = P (T/2) := hPall ht
    _ = P 0 := (hPall ⟨le_rfl, hT.le⟩).symm
    _ = _ := by simp [P, hU0]


end Mo94416.HeatTimeBridge

/-! Integrated heat evolution for a dense injective Hilbert form embedding. -/

namespace Mo94416.FormHeat

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

variable {V H E : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every bulk datum produces an integrated weak solution. Its form lift is square
integrable all the way to the initial time. -/
theorem exists_integrated_complex_heat
    (i : V →L[ℂ] H) (k : V →L[ℂ] E)
    (hi : ‖i‖ ≤ 1) (hinj : Function.Injective i) (hdense : DenseRange i)
    (hInner : ∀ v w : V,
       inner ℂ v w = inner ℂ (i v) (i w) + inner ℂ (k v) (k w))
    {T : ℝ} (hT : 0 < T) (f : H) :
    ∃ (U : ℝ → H) (L : ℝ → V),
      ContinuousOn U (Icc 0 T) ∧ U 0 = f ∧
      MemLp L 2 (volume.restrict (Icc 0 T)) ∧
      (∀ t > 0, U t = i (L t)) ∧
      ∀ t ∈ Icc 0 T, ∀ v : V,
        inner ℂ (U t) (i v) + (∫ s in 0..t, inner ℂ (k (L s)) (k v)) =
          inner ℂ f (i v) := by
  let U := fun t => formHeatSemigroup i hi t f
  let L := fun t => formHeatLift i hi t f
  let D := fun t => formHeatVelocity i hi t f
  have hU0 : U 0 = f := by simp [U, formHeatSemigroup_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hLift (t : ℝ) (ht : 0 < t) : U t = i (L t) := by
    simp [U, L, formHeatSemigroup_eq_lift i hi ht]
  have hL : ContinuousOn L (Ioi 0) := (formHeatLift_continuousOn i hi).clm_apply continuousOn_const
  have hU : ContinuousOn U (Icc 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | hp
    · subst t
      have hR : ContinuousWithinAt U (Ioi 0) 0 := by
        unfold ContinuousWithinAt
        rw [hU0]
        exact formHeatSemigroup_tendsto_zero i hi hinj hdense f
      exact (continuousWithinAt_Ioi_iff_Ici.mp hR).mono Icc_subset_Ici_self
    · have hcont : ContinuousAt (fun s => i (L s)) t :=
        i.continuous.continuousAt.comp (hL.continuousAt (Ioi_mem_nhds hp))
      apply (ContinuousAt.congr_of_eventuallyEq hcont ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hp] with s hs
      exact hLift s hs
  have hBound (t : ℝ) (_ht : 0 < t) : ‖U t‖ ≤ ‖f‖ :=
    (formHeatSemigroup i hi t).le_opNorm f |>.trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (norm_formHeatSemigroup_le_one i hi t) (norm_nonneg f)))
  have hDer (t : ℝ) (ht : 0 < t) : HasDerivAt U (D t) t := by
    apply (formHeatLift_hasDerivAt i hi ht f).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hLift s hs
  have hWeak (t : ℝ) (ht : 0 < t) (v : V) :
      inner ℂ (D t) (i v) = -inner ℂ (k (L t)) (k v) := by
    have H := formHeat_weak i hi ht f v
    change inner ℂ (D t) (i v) =
      -(inner ℂ (L t) v - inner ℂ (i (L t)) (i v)) at H
    simpa only [hInner (L t) v, add_sub_cancel_left] using H
  have hNorm (v : V) : ‖v‖ ^ 2 = ‖i v‖ ^ 2 + ‖k v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
    change (inner ℂ (i v) (i v) + inner ℂ (k v) (k v)).re = _
    rw [Complex.add_re]
    exact congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (i v)).symm
      (norm_sq_eq_re_inner (𝕜 := ℂ) (k v)).symm
  obtain ⟨hLP, hEq⟩ :=
    HeatTimeBridge.integrated_balance_of_positive_time i k hNorm hT
      hU hU0 hL hLift hBound hDer hWeak
  exact ⟨U, L, hU, hU0, hLP, hLift, hEq⟩


end Mo94416.FormHeat

/-! The complexification of a real Hilbert space, with the Hilbert product norm. -/

namespace Mo94416.Complexification

noncomputable section

open scoped InnerProductSpace

/-- Two real coordinates with the ℓ² product norm. -/
def Complexified (H : Type*) := WithLp 2 (H × H)

variable {H W : Type*}

def mk (x y : H) : Complexified H := WithLp.toLp 2 (x, y)

def real (x : Complexified H) : H := (WithLp.ofLp x).1
def imag (x : Complexified H) : H := (WithLp.ofLp x).2

@[simp] theorem real_mk (x y : H) : real (mk x y) = x := rfl
@[simp] theorem imag_mk (x y : H) : imag (mk x y) = y := rfl

theorem ext {x y : Complexified H} (hre : real x = real y) (him : imag x = imag y) :
    x = y := WithLp.ofLp_injective 2 (Prod.ext hre him)

variable [NormedAddCommGroup H]

instance : NormedAddCommGroup (Complexified H) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (H × H)))

instance [NormedSpace ℝ H] : NormedSpace ℝ (Complexified H) :=
  inferInstanceAs (NormedSpace ℝ (WithLp 2 (H × H)))

instance [CompleteSpace H] : CompleteSpace (Complexified H) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (H × H)))

@[simp] theorem real_zero : real (0 : Complexified H) = 0 := rfl
@[simp] theorem imag_zero : imag (0 : Complexified H) = 0 := rfl

@[simp] theorem real_add (x y : Complexified H) : real (x + y) = real x + real y := rfl
@[simp] theorem imag_add (x y : Complexified H) : imag (x + y) = imag x + imag y := rfl

@[simp] theorem real_neg (x : Complexified H) : real (-x) = -real x := rfl
@[simp] theorem imag_neg (x : Complexified H) : imag (-x) = -imag x := rfl

section RealLinear

variable [NormedSpace ℝ H]

@[simp] theorem real_smul (t : ℝ) (x : Complexified H) : real (t • x) = t • real x := rfl
@[simp] theorem imag_smul (t : ℝ) (x : Complexified H) : imag (t • x) = t • imag x := rfl

private noncomputable def rotation : Module.End ℝ (Complexified H) where
  toFun x := mk (-imag x) (real x)
  map_add' x y := by apply ext <;> simp [add_comm]
  map_smul' t x := by apply ext <;> simp

private theorem rotation_sq :
    (rotation (H := H)) * rotation = -1 := by
  apply LinearMap.ext
  intro x
  change rotation (rotation x) = -x
  apply ext <;> simp [rotation]

noncomputable instance complexModule : Module ℂ (Complexified H) :=
  Module.compHom (Complexified H) (Complex.liftAux (rotation (H := H)) rotation_sq).toRingHom

theorem smul_eq (z : ℂ) (x : Complexified H) :
    z • x = mk (z.re • real x - z.im • imag x) (z.re • imag x + z.im • real x) := by
  change Complex.liftAux (rotation (H := H)) rotation_sq z x = _
  rw [Complex.liftAux_apply]
  apply ext <;> simp [rotation, Module.algebraMap_end_apply, sub_eq_add_neg]

@[simp] theorem real_complex_smul (z : ℂ) (x : Complexified H) :
    real (z • x) = z.re • real x - z.im • imag x := by rw [smul_eq, real_mk]

@[simp] theorem imag_complex_smul (z : ℂ) (x : Complexified H) :
    imag (z • x) = z.re • imag x + z.im • real x := by rw [smul_eq, imag_mk]

def realCLM : Complexified H →L[ℝ] H := WithLp.fstL 2 ℝ H H

def ofRealCLM : H →L[ℝ] Complexified H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] H))

@[simp] theorem realCLM_apply (x : Complexified H) : realCLM x = real x := rfl

@[simp] theorem ofRealCLM_apply (x : H) : ofRealCLM x = mk x 0 := rfl

end RealLinear

theorem norm_sq (x : Complexified H) : ‖x‖ ^ 2 = ‖real x‖ ^ 2 + ‖imag x‖ ^ 2 := by
  have h : ‖x‖ = Real.sqrt (‖real x‖ ^ 2 + ‖imag x‖ ^ 2) :=
    WithLp.prod_norm_eq_of_L2 (x : WithLp 2 (H × H))
  rw [h, Real.sq_sqrt (by positivity)]

variable [InnerProductSpace ℝ H]

noncomputable instance : NormedSpace ℂ (Complexified H) where
  norm_smul_le z x := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [norm_sq, real_complex_smul, imag_complex_smul, norm_sub_sq_real, norm_add_sq_real,
      mul_pow, Complex.sq_norm, Complex.normSq_apply, norm_sq]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm (imag x) (real x)]
    ring_nf
    exact le_rfl

noncomputable def complexInner (x y : Complexified H) : ℂ :=
  ⟨inner ℝ (real x) (real y) + inner ℝ (imag x) (imag y),
   inner ℝ (real x) (imag y) - inner ℝ (imag x) (real y)⟩

noncomputable instance : InnerProductSpace ℂ (Complexified H) where
  inner := complexInner
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = (complexInner x x).re
    rw [norm_sq]
    simp [complexInner]
  conj_inner_symm x y := by
    change star (complexInner y x) = complexInner x y
    apply Complex.ext
    all_goals simp only [complexInner, Complex.star_def, Complex.conj_re, Complex.conj_im]
    all_goals simp only [real_inner_comm (real y), real_inner_comm (imag y)]
    ring
  add_left x y w := by
    apply Complex.ext <;> simp only [complexInner, real_add, imag_add, inner_add_left,
      Complex.add_re, Complex.add_im] <;> ring
  smul_left x y z := by
    apply Complex.ext <;>
      simp only [complexInner, real_complex_smul, imag_complex_smul, inner_add_left,
        inner_sub_left, real_inner_smul_left, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im] <;> ring

@[simp] theorem re_inner_ofReal (x : Complexified H) (y : H) :
    (inner ℂ x (ofRealCLM y)).re = inner ℝ (real x) y := by
  simp [complexInner, inner, ofRealCLM_apply, inner_zero_right]

variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

noncomputable def map (T : H →L[ℝ] W) : Complexified H →L[ℂ] Complexified W :=
  ({ toFun := fun x => mk (T (real x)) (T (imag x))
     map_add' := by intro x y; apply ext <;> simp
     map_smul' := by intro z x; apply ext <;> simp } :
      Complexified H →ₗ[ℂ] Complexified W).mkContinuous ‖T‖ (fun x => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    change ‖mk (T (real x)) (T (imag x))‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2
    rw [norm_sq, real_mk, imag_mk, mul_pow, norm_sq, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2))

@[simp] theorem real_map (T : H →L[ℝ] W) (x : Complexified H) :
    real (map T x) = T (real x) := rfl

@[simp] theorem imag_map (T : H →L[ℝ] W) (x : Complexified H) :
    imag (map T x) = T (imag x) := rfl

@[simp] theorem map_ofReal (T : H →L[ℝ] W) (x : H) :
    map T (ofRealCLM x) = ofRealCLM (T x) := by apply ext <;> simp

theorem norm_map_le (T : H →L[ℝ] W) : ‖map T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem injective_map {T : H →L[ℝ] W} (hT : Function.Injective T) :
    Function.Injective (map T) := by
  intro x y hxy
  exact ext (hT (congrArg real hxy)) (hT (congrArg imag hxy))

theorem denseRange_map {T : H →L[ℝ] W} (hT : DenseRange T) :
    DenseRange (map T) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ W W).toHomeomorph
  change Dense (Set.range (map T) : Set (WithLp 2 (W × W)))
  apply e.isDenseEmbedding.dense_image.mp
  have h : e '' Set.range (map T) = Set.range (Prod.map T T) := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨(real z, imag z), rfl⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨map T (mk a b), ⟨mk a b, rfl⟩, rfl⟩
  rw [h]
  exact hT.prodMap hT


end
end Mo94416.Complexification

/-! Integrated heat evolution for real Hilbert form embeddings. -/

namespace Mo94416.FormHeat

open Set MeasureTheory
open scoped ENNReal Interval

variable {V H E : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every initial mass datum has a continuous real bulk solution with square-integrable
form lift and the integrated real weak identity. -/
theorem exists_integrated_real_heat
    (i : V →L[ℝ] H) (k : V →L[ℝ] E)
    (hi : ‖i‖ ≤ 1) (hinj : Function.Injective i) (hdense : DenseRange i)
    (hInner : ∀ v w : V,
       inner ℝ v w = inner ℝ (i v) (i w) + inner ℝ (k v) (k w))
    {T : ℝ} (hT : 0 < T) (f : H) :
    ∃ (U : ℝ → H) (L : ℝ → V),
      ContinuousOn U (Icc 0 T) ∧ U 0 = f ∧
      MemLp L 2 (volume.restrict (Icc 0 T)) ∧
      (∀ t > 0, U t = i (L t)) ∧
      ∀ t ∈ Icc 0 T, ∀ v : V,
        inner ℝ (U t) (i v) + (∫ s in 0..t, inner ℝ (k (L s)) (k v)) =
          inner ℝ f (i v) := by
  let ic := Complexification.map i
  let kc := Complexification.map k
  have hc : ∀ v w : Complexification.Complexified V,
      inner ℂ v w = inner ℂ (ic v) (ic w) + inner ℂ (kc v) (kc w) := by
    intro v w
    change Complexification.complexInner v w =
      Complexification.complexInner (ic v) (ic w) + Complexification.complexInner (kc v) (kc w)
    apply Complex.ext <;> simp only [ic, kc, Complexification.complexInner,
      Complexification.real_map, Complexification.imag_map, Complex.add_re, Complex.add_im,
      hInner] <;> ring
  obtain ⟨U, L, hUC, hU0, hLP, hLift, hEq⟩ :=
    exists_integrated_complex_heat ic kc ((Complexification.norm_map_le i).trans hi)
      (Complexification.injective_map hinj) (Complexification.denseRange_map hdense)
      hc hT (Complexification.ofRealCLM f)
  refine ⟨fun t => Complexification.realCLM (U t), fun t => Complexification.realCLM (L t),
    Complexification.realCLM.continuous.comp_continuousOn hUC, ?_,
    Complexification.realCLM.comp_memLp' hLP, ?_, ?_⟩
  · change Complexification.realCLM (U 0) = f
    rw [hU0]
    simp
  · intro t ht
    change Complexification.realCLM (U t) = i (Complexification.realCLM (L t))
    rw [hLift t ht]
    rfl
  · intro t ht v
    let w := Complexification.ofRealCLM v
    let F : ℝ → ℂ := fun s => inner ℂ (kc (L s)) (kc w)
    have hFi : IntegrableOn F (Icc 0 T) :=
      MemLp.integrable (by norm_num) ((kc.comp_memLp' hLP).inner_const (kc w))
    have hInt : IntervalIntegrable F volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hFi.mono_set (Icc_subset_Icc_right ht.2))
    have b := congrArg Complex.reCLM (hEq t ht w)
    change Complex.reCLM (inner ℂ (U t) (ic w) + ∫ s in 0..t, F s) =
      Complex.reCLM (inner ℂ (Complexification.ofRealCLM f) (ic w)) at b
    rw [map_add, ← Complex.reCLM.intervalIntegral_comp_comm hInt] at b
    simp only [ic, kc, F, w, Complexification.map_ofReal] at b
    change (inner ℂ (U t) (Complexification.ofRealCLM (i v))).re +
      (∫ s in 0..t, (inner ℂ (Complexification.map k (L s))
        (Complexification.ofRealCLM (k v))).re) =
        (inner ℂ (Complexification.ofRealCLM f) (Complexification.ofRealCLM (i v))).re at b
    simp only [Complexification.re_inner_ofReal, Complexification.real_map] at b
    simpa only [Complexification.realCLM_apply, Complexification.ofRealCLM_apply,
      Complexification.real_mk] using b


end Mo94416.FormHeat

open MeasureTheory Set OMA.S_mo_94416

theorem OMA.solution : type_of% @OMA.S_mo_94416.main := by
  intro n A h hA hh
  have hclosed : ∀ e : Energy A, (0, e) ∈ formDomain A h → e = 0 :=
    fun _ he => formDomain_closable hA hh he
  refine ⟨graphStiffness_mul_metric, hclosed, graphStiffnessSqrt_inner,
    fun _ _ hf hφ => coordinate_integration_by_parts hA hh hf hφ, ?_⟩
  intro T hT f
  obtain ⟨U, L, hUC, hU0, hLP, hLift, hEq⟩ := Mo94416.FormHeat.exists_integrated_real_heat
    (formInclusion A h) (formGradient A h) (formInclusion_norm_le A h)
    (formInclusion_injective hclosed) (formInclusion_dense hA hh) formHilbert_inner hT f
  exact ⟨weakHeat_exists_of_form_lift U L hUC hU0 hLP hLift hEq,
    fun _ _ hu hv => weakHeat_unique_of_closable hT hclosed hu hv⟩
