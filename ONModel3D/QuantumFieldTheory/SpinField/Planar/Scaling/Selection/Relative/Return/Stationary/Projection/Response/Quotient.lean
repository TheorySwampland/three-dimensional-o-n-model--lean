module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Response.Operator
public import UniqueCFT.Analysis.Rigidity.Arc.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Identity

/-! The real root gradient determines the response on each common
stationary quotient. The finite jet of the response uses only finitely
many real linear combinations of the input gradient readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Restart.Layer (gradient)
open UniqueCFT.Rigidity.Arc (read_box Jet)
open Finset Module MvPowerSeries IsLocalRing
open Stress.Fixed.Construction.Mesh.Root.Block (width)

private theorem factor_linear {E G H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
    (P : E →ₗ[ℝ] G) (D : E →ₗ[ℝ] H) (h : LinearMap.ker P ≤ LinearMap.ker D) :
    ∃ B : G →ₗ[ℝ] H, B.comp P = D := by
  obtain ⟨R,hR⟩ := (LinearMap.range P).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨(((LinearMap.ker P).liftQ D h).comp P.quotKerEquivRange.symm.toLinearMap).comp R,?_⟩
  ext x
  let y : LinearMap.range P := ⟨P x, LinearMap.mem_range_self P x⟩
  have hy : R (P x) = y := DFunLike.congr_fun hR y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hy,LinearMap.comp_apply]
  dsimp only [LinearEquiv.coe_coe,y]
  rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.liftQ_apply]

section Lift

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℝ R]
    {G H : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] R) {M : ℕ}
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)

include hφ in
theorem lift_read_zero (B : (ι →₀ ℕ) → G →ₗ[ℝ] H) (w : Series ι G)
    (hw : ∀ L : Dual ℝ G, φ (evaluate L w) = 0) (L : Dual ℝ H) :
    φ (evaluate L (lift B w)) = 0 := by
  let p := ∑ a ∈ Jet.box ι M, (monomial a (1 : ℝ)) • linear (B a) w
  have hp (d : ι →₀ ℕ) (hd : d ∈ Jet.box ι M) : term d p = term d (lift B w) := by
    simp only [p,map_sum,term_smul,term_linear,lift_term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb₁ : b.1 ∈ Jet.box ι M := by
      have hbd : b.1 ≤ d := le_self_add.trans_eq (mem_antidiagonal.mp hb)
      let _ : DecidableEq ι := Classical.decEq ι
      exact Finset.mem_Iic.mpr (hbd.trans (Finset.mem_Iic.mp hd))
    rw [Finset.sum_eq_single_of_mem b.1 hb₁]
    · rw [coeff_monomial_same,one_smul]
    · intro a ha hne
      rw [coeff_monomial_ne hne.symm,zero_smul]
  have he : φ (evaluate L (lift B w)) = φ (evaluate L p) := by
    rw [read_box φ hφ,read_box φ hφ]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [evaluate_coeff,evaluate_coeff,hp d hd]
  rw [he]
  simp only [p,map_sum,evaluate_smul,evaluate_linear,map_mul,hw,mul_zero,sum_const_zero]

end Lift

section Response

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] {q : Letters A} {m : ℕ} {K : Channel (width m) A}
    {hk : K.push q = q} {e : Estimates hk}
    {S : ℕ → Finset Site} {h : Series ι (regular hk)} {h₀ : term 0 h = 0}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (he : Screen e) (hh : Homogeneous q)
    (hS : S = cubes.box ∨ ∃ i, S = puncture i)
    (hT : Predicts (weight_box e h h₀) S T)
    (hU : Predicts (weight_box e h h₀) cubes.box U) (f : regular hk)

include hU in
theorem summedResponse_read_eq {R : Type} [CommRing R] [Algebra ℝ R]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] R) {M : ℕ}
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)
    (j : ι) (u w : Series ι (regular hk))
    (hw : ∀ L : Dual ℝ (regular hk),
      φ (evaluate (L.comp (gradient hh e 0)) u) = φ (evaluate (L.comp (gradient hh e 0)) w))
    (L : Dual ℝ (regular hk)) :
    φ (evaluate L (summedResponse he hh hS hT f u)) =
      φ (evaluate L (summedResponse he hh hS hT f w)) := by
  let P := gradient hh e 0
  let D := summedCoefficient he hh hS hT f
  let g := linear P (u-w)
  choose B hB using fun d => factor_linear P (D d)
    (summedCoefficient_kernel he hh hS hT f hU j d)
  have hD : summedResponse he hh hS hT f (u-w) = lift B g := by
    apply Series.ext
    intro d
    rw [summedResponse,lift_term,lift_term]
    refine Finset.sum_congr rfl fun a _ => ?_
    change D a.1 (term a.2 (u-w)) = B a.1 (term a.2 (linear P (u-w)))
    rw [← hB a.1,LinearMap.comp_apply,term_linear]
  have hg (l : Dual ℝ (regular hk)) : φ (evaluate l g) = 0 := by
    simp only [g,evaluate_linear,map_sub,P,hw,sub_self]
  have hz := lift_read_zero φ hφ B g hg L
  rwa [← hD,map_sub,map_sub,map_sub,sub_eq_zero] at hz

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
