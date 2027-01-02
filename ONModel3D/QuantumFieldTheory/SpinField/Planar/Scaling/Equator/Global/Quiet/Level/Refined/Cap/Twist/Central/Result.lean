module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Read
import Mathlib.Tactic.Linarith

/-! One vector approximates both the complex response on a common preparation and the real response on every self-adjoint test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

theorem result (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hF : Fast.Test M Ω F P m) (hP : 0 ≤ P) (hA : 1 ≤ A)
    (hk : 4 ≤ k) (hm : 2*(m:ℝ) ≤ k)
    (hz : ⟪Ω,z⟫_ℂ = 0) (hp : Prepared M.commutant Ω z A) :
    let D := fee A P m k
    ∃ x ∈ (standard u v).toClosedSubmodule, ‖x‖ ≤ D ∧
      (∀ Y ∈ M.commutant, star Y = Y →
        ‖⟪Y Ω,x⟫_ℂ - (response F Ω (Y Ω) : ℂ)‖ ≤ D * exp (-k) * ‖Y‖) ∧
      ‖⟪x,z⟫_ℂ - 2 * Echo.value F Ω z‖ ≤ D * exp (-k) := by
  have hk' : 1 ≤ k := by linarith only [hk]
  obtain ⟨x,hx,h⟩ := point u v hΩ hF hP hA hk'
  exact ⟨x,hx,by linarith only [h.norm,norm_nonneg x,fee_le hA hP hk' m],
    fun _ hy hs => h.self hF.affine hP hA hk' hy hs,h.read u v hΩ hF hP hA hk' hm hz hp⟩

omit [CompleteSpace H] in
theorem paired {G : H → ℝ} {D E : ℝ}
    (hx : ‖⟪x,z⟫_ℂ - 2 * Echo.value F Ω z‖ ≤ D)
    (hy : ‖⟪y,z⟫_ℂ - 2 * Echo.value G Ω z‖ ≤ E)
    (he : Echo.value F Ω z = Echo.value G Ω z) :
    ‖⟪z,x⟫_ℂ - ⟪z,y⟫_ℂ‖ ≤ D+E := by
  rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  rw [he] at hx
  rw [norm_sub_rev] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
