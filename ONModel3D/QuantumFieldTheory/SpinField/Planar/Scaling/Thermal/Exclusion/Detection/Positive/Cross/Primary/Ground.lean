module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Wave

/-! The preimage of a translated ground wave still has its original
charge and energy. Simplicity thus forces a scalar, without any
hypothesis on a second distance or on a continuous point orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter
open Selection.Threshold (Fiber level)
open Mixing (RegularHeat SimpleBottom)
open Delete.Exterior (Motion System)
open Cross.Ratio (step frame)
open Signed (Realization)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {t b : ℝ} {J : ℕ} {χ ψ : P.Charge}
  {R : Requirement P l N}

theorem charge (hc : G.Charge χ ψ) (hp : ∀ y, G.H (P.project χ y) = P.project χ (G.H y))
    (ht : 1 < t) (x : P.E) :
    flow G t (P.project χ x) = P.project χ (flow G t x) := by
  have ht' := zero_lt_one.trans ht
  have hs := sub_pos.mpr ht
  simp only [flow,step,ContinuousLinearMap.comp_apply]
  rw [hc.scale _ (inv_pos.mpr hs),hp,hc.scale _ hs,hc.scale _ (inv_pos.mpr ht')]

theorem scalar (Y : Realization (frame A G) χ ψ R)
    (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (hu : terminal χ (G.terminal 1) = P.ground χ)
    (hc : G.Charge χ ψ) (hp : ∀ y, G.H (P.project χ y) = P.project χ (G.H y))
    (hs : SimpleBottom P χ) (ht : 1 < t) :
    ∃ c : ℝ, flow G t (P.ground χ) = c • P.ground χ := by
  obtain ⟨x,hx⟩ := preimage Y h hn hh hu ht
  have ho : P.project χ x = x := by
    apply G.terminal_injective one_pos
    rw [hc.commute one_pos,← hx,← charge hc hp ht,← hc.commute one_pos,P.own]
  have he : x ∈ level P.heat (P.bottom χ) := by
    apply converse h hn hh
    rw [← hx,product h hn hh (by norm_num) ht,mul_comm (2:ℝ),
      ← product h hn hh ht (by norm_num),eigen h hn (P.eigen χ),map_smul]
  obtain ⟨c,hc'⟩ := hs x he ho
  rw [hc',map_smul,Ratio.output hu,map_smul,smul_comm c] at hx
  exact ⟨c,smul_right_injective _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end
