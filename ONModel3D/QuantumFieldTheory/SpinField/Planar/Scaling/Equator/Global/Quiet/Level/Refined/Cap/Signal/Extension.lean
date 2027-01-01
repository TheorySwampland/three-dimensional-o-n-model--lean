module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Vector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Vector
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Apply real Hahn–Banach on the finitely supported families of paired states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal


open Cap.Row (self)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open Filter
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x a : H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H} {U : Motion H}
    {F : H → ℝ} {C : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

def Estimate (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (U : Motion H)
    (K : Submodule ℂ H) (F : H → ℝ) (C : ℝ) : Prop :=
  ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
    (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) → (∀ i, z i ∈ K) →
    |∑ i, c i * F (x i)| ≤ C * ‖Scalar.center Ω U (total c z)‖

theorem Estimate.extension (h : Estimate u v U K F C) (hc : 0 ≤ C) :
    ∃ w : H, ∀ x a, Quarter.Pairs u v x a 1 → ‖x‖ = 1 → a ∈ K →
      F x = (⟪w,a⟫_ℂ).re := by
  classical
  let I := {p : H × H // Quarter.Pairs u v p.1 p.2 1 ∧ ‖p.1‖ = 1 ∧ p.2 ∈ K}
  let L : (I →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun p : I => F p.val.1)
  let T : (I →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ (fun p : I => Scalar.center Ω U p.val.2)
  have ht (b : I →₀ ℝ) : |L b| ≤ C * ‖T b‖ := by
    have hh := h (x := fun p : b.support => p.val.val.1)
      (z := fun p : b.support => p.val.val.2) (fun p => b p.val)
      (fun p => p.val.property.1) (fun p => p.val.property.2.1) (fun p => p.val.property.2.2)
    rw [← maps] at hh
    simp only [L,T,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,
      ← Finset.sum_coe_sort b.support]
    simpa only [total,Complex.coe_smul] using hh
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (x : LinearMap.range T) : T (g x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hg x)
  have hl (x : LinearMap.range T) :
      |(L.comp g) x| ≤ C * ‖(LinearMap.range T).subtype x‖ := by
    rw [LinearMap.comp_apply]
    exact (ht (g x)).trans_eq (by rw [he]; rfl)
  obtain ⟨z,_,hz'⟩ := Row.extension (LinearMap.range T).subtype (L.comp g) hc hl
  have hz (v : I →₀ ℝ) : L v = ⟪z,T v⟫_ℝ := by
    have hh := ht (g (T.rangeRestrict v) - v)
    rw [map_sub,map_sub,he,show (T.rangeRestrict v).val = T v from rfl,sub_self,norm_zero,mul_zero,
      abs_nonpos_iff,sub_eq_zero] at hh
    exact hh.symm.trans (hz' (T.rangeRestrict v))
  refine ⟨(Scalar.center Ω U).adjoint z,fun x a hp hx ha => ?_⟩
  let p : I := ⟨(x,a),hp,hx,ha⟩
  have he := hz (Finsupp.single p 1)
  rw [real_inner_eq_re_inner ℂ] at he
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa only [L,T,p,Finsupp.linearCombination_single,one_smul] using! he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
