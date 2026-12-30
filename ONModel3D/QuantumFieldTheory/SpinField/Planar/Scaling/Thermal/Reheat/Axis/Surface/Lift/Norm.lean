module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich

/-! The norm estimate needs moments on a generating set only. Power
bounds are stable under linear combination, then self-adjointness and
density give the operator inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

private theorem norm_bound {A : H →L[ℂ] H} {R : ℝ} (ha : IsSelfAdjoint A)
    (hR : 0 ≤ R) {D : Set H} (hD : Dense (Submodule.span ℂ D : Set H))
    (hp : ∀ x ∈ D, ∃ K ≥ (0:ℝ), ∀ n : ℕ, (⟪x,(A^n) x⟫_ℂ).re ≤ K * R^n) :
    ‖A‖ ≤ R := by
  refine Transfer.norm_le_of_power_bound ha hD hR (fun x hx => ?_)
  change x ∈ Submodule.span ℂ D at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K,hK,hp⟩ := hp x hx
    refine ⟨Real.sqrt K,Real.sqrt_nonneg _,fun n => ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hR _))).mp
    rw [mul_pow, Real.sq_sqrt hK, ← pow_mul, mul_comm n 2, ← Transfer.even_moment_eq ha]
    exact hp _
  | zero => exact ⟨0,le_rfl,fun n => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨K,hK,hx⟩ := hx
    obtain ⟨L,hL,hy⟩ := hy
    refine ⟨K+L,add_nonneg hK hL,fun n => ?_⟩
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  | smul c x _ hx =>
    obtain ⟨K,hK,hx⟩ := hx
    refine ⟨‖c‖*K,mul_nonneg (norm_nonneg _) hK,fun n => ?_⟩
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)

theorem Wick.sandwich {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S)
    (h : Wick T C Ω B) (hd : cyclic C Ω B = ⊤)
    (b : Cut) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hb : ∀ n, (∫ w, (middle T b s n w)^2 ∂Q.toMeasure) ≤ R^n) :
    ‖Probe.damp C s (B b)‖ ≤ 1+R := by
  have hsa : IsSelfAdjoint (Probe.damp C s (B b)) :=
    Transfer.sandwich_selfAdjoint (heat_self h.clock hs.le) (h.self b)
  have hd' : Dense (Submodule.span ℂ (seeds C Ω B) : Set H) := by
    intro x
    change x ∈ cyclic C Ω B
    rw [hd]
    exact Submodule.mem_top
  refine norm_bound hsa (add_nonneg zero_le_one hR) hd' ?_
  rintro _ ⟨l,hl,rfl⟩
  exact Wick.powers hS hQ h b hs hR hb hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
