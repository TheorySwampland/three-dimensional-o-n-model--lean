module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Extend
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Vector
import Mathlib.Tactic.Positivity

/-! Extend the total discrepancy on prepared magnetic states with its actual norm bound. A centered signed packet is used only on the right side of the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Filter Set
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x y z a : H} {U : Motion H}
    {F G : H → ℝ} {C P : ℝ} {K : Submodule ℂ H} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {m : ℕ} {Y : ℕ → Row.self B}

theorem residual (h : Signal.Estimate u v U K F C) (hc : 0 ≤ C) :
    ∃ z, ‖z‖ ≤ C*‖Scalar.center Ω U‖ ∧ ∀ x a, Quarter.Pairs u v x a 1 →
      ‖x‖ = 1 → a ∈ K → F x = (⟪z,a⟫_ℂ).re := by
  classical
  let I := {p : H × H // Quarter.Pairs u v p.1 p.2 1 ∧ ‖p.1‖ = 1 ∧ p.2 ∈ K}
  let L : (I →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun p : I => F p.val.1)
  let T : (I →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ (fun p : I => p.val.2)
  have ht (b : I →₀ ℝ) : |L b| ≤ C*‖Scalar.center Ω U‖ * ‖T b‖ := by
    have hh := h (x := fun p : b.support => p.val.val.1)
      (z := fun p : b.support => p.val.val.2) (fun p => b p.val)
      (fun p => p.val.property.1) (fun p => p.val.property.2.1) (fun p => p.val.property.2.2)
    have he := hh.trans (mul_le_mul_of_nonneg_left ((Scalar.center Ω U).le_opNorm _) hc)
    simp only [L,T,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,
      ← Finset.sum_coe_sort b.support,mul_assoc]
    simpa only [Signal.total,Complex.coe_smul] using he
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (x : LinearMap.range T) : T (g x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hg x)
  have hl (x : LinearMap.range T) :
      |(L.comp g) x| ≤ C*‖Scalar.center Ω U‖ * ‖(LinearMap.range T).subtype x‖ := by
    rw [LinearMap.comp_apply]
    exact (ht (g x)).trans_eq (by rw [he]; rfl)
  obtain ⟨z,hz,hz'⟩ := Row.extension (LinearMap.range T).subtype (L.comp g)
    (mul_nonneg hc (norm_nonneg _)) hl
  have hv (v : I →₀ ℝ) : L v = ⟪z,T v⟫_ℝ := by
    have hh := ht (g (T.rangeRestrict v) - v)
    rw [map_sub,map_sub,he,show (T.rangeRestrict v).val = T v from rfl,sub_self,norm_zero,mul_zero,
      abs_nonpos_iff,sub_eq_zero] at hh
    exact hh.symm.trans (hz' (T.rangeRestrict v))
  refine ⟨z,hz,fun x a hp hx ha => ?_⟩
  let p : I := ⟨(x,a),hp,hx,ha⟩
  have hh := hv (Finsupp.single p 1)
  rw [real_inner_eq_re_inner ℂ] at hh
  simpa only [L,T,p,Finsupp.linearCombination_single,one_smul] using! hh

theorem reality (ht : Tendsto (fun n => Row.quarter u v (Y n)) atTop (𝓝 z))
    (hp : Quarter.Pairs u v x a 1) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) :
    ⟪z,a⟫_ℂ = (⟪z,a⟫_ℝ:ℂ) := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  obtain ⟨V,_,_,_,hv,hu⟩ := Match.sequence hp hΩ hx
  have hh := Match.weak hp (fun n => (hv n).1.remote) hu (fun n => (hv n).2.2) ht
  rw [real_inner_eq_re_inner ℂ]
  refine tendsto_nhds_unique_of_eventuallyEq hh (((Complex.continuous_re.tendsto _).comp hh).ofReal)
    (.of_forall fun n => ?_)
  have he := Image.real u v ht ⟨_,mul_mem (star_mem (hv n).1.remote) (hv n).1.remote,by simp⟩
  rw [real_inner_eq_re_inner ℂ] at he
  exact he

theorem correction (h : Signal.Estimate u v U K F C) (hc : 0 ≤ C) (hΩ : ‖Ω‖ = 1) :
    ∃ z Y, ‖z‖ ≤ C*‖Scalar.center Ω U‖ ∧ Signal.Represents u v K F z Y := by
  obtain ⟨z,hz,hg⟩ := residual h hc
  obtain ⟨w,Z,hw,ht,he⟩ := Match.projection u v z
  refine ⟨w,Z,hw.trans hz,ht,fun x a hp hx ha => ?_⟩
  rw [hg x a hp hx ha,reality ht hp hΩ hx,← Signal.weak hp hΩ hx z w he,
    real_inner_eq_re_inner ℂ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
