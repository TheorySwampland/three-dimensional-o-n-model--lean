module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Unit

/-! The normalized unit vector also identifies the energy of its
inversion. No global commutation of inversion and radial heat is
needed. The adjoint charge supplies the inverted positive-time orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter
open Selection.Threshold (Fiber level)
open Mixing (RegularHeat SimpleBottom)
open Delete.Exterior (Motion System PointField)
open Cross.Ratio (frame)
open Signed (Label Sector)
open Block (opposite)

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} [l.NeBot]
  {N : ι → ℕ} {P : Fiber} [CompleteSpace P.E] {A : Frame P l}
  {G : Motion P} {b : ℝ} {J : ℕ} {χ : P.Charge}

theorem dual (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (hu : terminal χ (G.terminal 1) = P.ground χ) :
    G.J (P.ground χ) ∈ level P.heat (P.bottom χ) := by
  have hT : G.terminal 1 (G.J (P.ground χ)) = (2:ℝ)^(-P.bottom χ) • G.J (P.ground χ) := by
    simp only [Motion.terminal,ContinuousLinearMap.comp_apply,G.twice,mul_one,
      Ratio.direct h hn hu,map_smul,G.reflect _ (by norm_num : (0:ℝ)<2)]
    rw [G.product _ (by norm_num) _ (by norm_num),mul_inv_cancel₀ (by norm_num),G.identity]
  apply converse h hn hh
  rw [hT,map_smul,twice,Ratio.inverted hu,map_smul,Ratio.dilate G (by norm_num)]

variable {R : Label Γ → Requirement P l N} {H : Sector P Γ}
  (Y : H.Family (frame A G) R)
  (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
  (hu : ∀ k, terminal (H.charge k) (G.terminal 1) = P.ground (H.charge k))
  (hc : ∀ k, G.Charge (H.charge k) (H.adjoint k))
  (he : ∀ k, H.adjoint k = H.charge (opposite k))

include Y h hn hh hu hc he

theorem forward (k : Label Γ) : G.Forward (P.bottom (H.charge k)) (P.ground (H.charge k)) := by
  have hp : P.project (H.charge (opposite k)) (G.J (P.ground (H.charge k))) =
      G.J (P.ground (H.charge k)) := by rw [← he,← (hc k).flip,P.own]
  have hd : P.bottom (H.charge (opposite k)) = P.bottom (H.charge k) := by rw [← he,H.equal]
  obtain ⟨c,hc'⟩ := H.simple _ _ (by rw [hd]; exact dual h hn hh (hu k)) hp
  have ht := third (Y (opposite k)) h hn hh (hu _) (hc _)
    (Block.commute H he hc _) (H.simple _)
  apply Ratio.forward h hn hh (hu k)
  rw [hc',map_smul,map_smul,ht,map_smul,hd,smul_comm c]

theorem point_field (k : Label Γ) :
    PointField A (G.orbit (P.bottom (H.charge k)) (P.ground (H.charge k)))
      (P.bottom (H.charge k)) (Y k).K :=
  field (Y k) h hn hh (hu _) (hc _) (Block.commute H he hc _) (H.simple k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end
