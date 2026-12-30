module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Derive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.FunProp

/-! Averages of an operator over a strongly continuous group of motions with a
smooth weight. The average moves smoothly in norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {N : VonNeumannAlgebra H} {X Y : H →L[ℂ] H} {g h : ℝ → ℝ}

/-- Strong continuity of the group. -/
def Strong (U : ℝ → Motion H) : Prop := ∀ v, Continuous fun t => U t v

theorem moved_norm (X : H →L[ℂ] H) (t : ℝ) : ‖moved U X t‖ = ‖X‖ :=
  StarAlgEquiv.norm_map (U t).conjStarAlgEquiv X

omit [CompleteSpace H] in
theorem Group.symm (h : Group U) (t : ℝ) : (U t).symm = U (-t) := by
  have he : U t * U (-t) = 1 := by rw [← h.add,add_neg_cancel,h.zero]
  exact (mul_eq_one_iff_eq_inv'.mp he).symm

theorem Group.moved_continuous (hU : Group U) (hs : Strong U) (X : H →L[ℂ] H) (v : H) :
    Continuous fun t => moved U X t v := by
  have h₁ : Continuous fun p : ℝ × H => U p.1 p.2 := by
    refine continuous_iff_continuousAt.mpr fun ⟨t,w⟩ => ?_
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have ha := Metric.tendsto_nhds.mp ((hs w).tendsto t) (ε/2) (half_pos hε)
    have hb := Metric.ball_mem_nhds w (half_pos hε)
    filter_upwards [prod_mem_nhds ha hb] with p hp
    calc
      _ ≤ dist (U p.1 p.2) (U p.1 w) + dist (U p.1 w) (U t w) := dist_triangle ..
      _ < ε/2 + ε/2 := add_lt_add (by rw [(U p.1).dist_map]; exact hp.2) hp.1
      _ = ε := add_halves ε
  have h₂ : (fun t => moved U X t v) = fun t => U t (X (U (-t) v)) := by
    funext t
    rw [moved,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hU.symm]
  rw [h₂]
  exact h₁.comp (continuous_id.prodMk (X.continuous.comp ((hs v).comp continuous_neg)))

theorem Group.smear_integrable (hU : Group U) (hs : Strong U) (X : H →L[ℂ] H)
    (hg : Continuous g) (hc : HasCompactSupport g) (v : H) :
    Integrable fun t => g t • moved U X t v :=
  (hg.smul (hU.moved_continuous hs X v)).integrable_of_hasCompactSupport hc.smul_right

/-- The average of the moved operator with a real weight. It is zero when the weight
is not continuous with compact support. -/
def smear (hU : Group U) (hs : Strong U) (X : H →L[ℂ] H) (g : ℝ → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ t, g t • moved U X t v
      map_add' := fun v w => by
        simp only [map_add,smul_add]
        exact integral_add (hU.smear_integrable hs X hg hc v) (hU.smear_integrable hs X hg hc w)
      map_smul' := fun c v => by
        simp only [map_smul,smul_comm _ c]
        exact integral_smul c _ }
    (‖X‖ * ∫ t, |g t|) fun v => by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi := hU.smear_integrable hs X hg hc v
      rw [mul_right_comm,← integral_const_mul]
      refine integral_mono hi.norm ((hg.abs.integrable_of_hasCompactSupport hc.abs).const_mul _) fun t => ?_
      change ‖g t • moved U X t v‖ ≤ ‖X‖ * ‖v‖ * |g t|
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact ((moved U X t).le_opNorm v).trans_eq (by rw [moved_norm])

variable (hU : Group U) (hs : Strong U) (hg : Continuous g) (hc : HasCompactSupport g)

theorem smear_apply (v : H) : smear hU hs X g hg hc v = ∫ t, g t • moved U X t v := rfl

theorem smear_norm : ‖smear hU hs X g hg hc‖ ≤ ‖X‖ * ∫ t, |g t| :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)) _

/-- The average stays in an algebra which contains the moved operators on the support. -/
theorem smear_mem (hN : ∀ t, g t ≠ 0 → moved U X t ∈ N) : smear hU hs X g hg hc ∈ N := by
  rw [← N.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun T hT => ?_
  ext v
  change T (∫ t, g t • moved U X t v) = ∫ t, g t • moved U X t (T v)
  rw [← T.integral_comp_comm (hU.smear_integrable hs X hg hc v)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change T (g t • moved U X t v) = g t • moved U X t (T v)
  by_cases ht : g t = 0
  · rw [ht,zero_smul,zero_smul,map_zero]
  · rw [T.map_smul_of_tower]
    exact congrArg (g t • ·) (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hT _ (hN t ht)) v).symm

/-- Moving the average moves the weight. -/
theorem moved_smear (s : ℝ) (hg' : Continuous fun t => g (t - s))
    (hc' : HasCompactSupport fun t => g (t - s)) :
    moved U (smear hU hs X g hg hc) s = smear hU hs X (fun t => g (t - s)) hg' hc' := by
  ext v
  rw [smear_apply,moved,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,smear_apply]
  change (U s).toLinearIsometry.toContinuousLinearMap (∫ t, g t • moved U X t ((U s).symm v)) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (hU.smear_integrable hs X hg hc _),
    ← integral_sub_right_eq_self _ s]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change U s (g (t - s) • moved U X (t - s) ((U s).symm v)) = g (t - s) • moved U X t v
  have he := hU.moved_add (X := X) s (t - s)
  rw [add_sub_cancel] at he
  rw [he]
  exact (U s).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower (g (t - s)) _

theorem smear_comb (hh : Continuous h) (hh' : HasCompactSupport h) (b : ℝ)
    (hk : Continuous fun t => g t + b * h t) (hk' : HasCompactSupport fun t => g t + b * h t) :
    smear hU hs X (fun t => g t + b * h t) hk hk' =
      smear hU hs X g hg hc + b • smear hU hs X h hh hh' := by
  ext v
  change ∫ t, (g t + b * h t) • moved U X t v =
    (∫ t, g t • moved U X t v) + b • ∫ t, h t • moved U X t v
  rw [← integral_smul]
  refine Eq.trans ?_ (integral_add (f := fun t => g t • moved U X t v)
    (g := fun t => b • h t • moved U X t v) (hU.smear_integrable hs X hg hc v)
    ((hU.smear_integrable hs X hh hh' v).smul b))
  exact integral_congr_ae (.of_forall fun t => by simp only [add_smul,mul_smul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
