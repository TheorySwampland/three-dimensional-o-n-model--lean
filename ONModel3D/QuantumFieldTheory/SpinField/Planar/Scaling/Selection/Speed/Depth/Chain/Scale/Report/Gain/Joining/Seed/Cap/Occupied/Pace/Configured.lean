module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Second
import Mathlib.Tactic.NormNum

/-! Install the charged registration exactly at its quoted radius and mark, at the common physical sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Pace

open Network Network.Flow Critical Spherical
open Projection.Registration
open Mixed.Magnetic (mark)
open Quote (thin fineLoss Ready)
open Plane (ticket cold)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables}
    {l : Grade.Gain F o} {b : Mark.Book κ} {C A Δ ξ : ℝ}
    {M : Projection.Registration.Model F} {Q : FieldLaw 2} {P D : ℝ}

theorem arm (h : Ready l b Q Δ P D (thin F b ξ) M) :
    Arm.Conditions M (l.a*F.ratio.val^3) := by
  have ha := zero_lt_one.trans_le l.one
  have hm : M.mark ≤ Arm.reserve F l.a := by
    rw [h.mark_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (thin F b ξ).le_one)
      (div_pos (markPrice_pos F.ratio.property) ha).le
  have hp := mul_pos ha (pow_pos F.ratio.property 3)
  exact ⟨hp,(mul_le_mul_of_nonneg_left hm hp.le).trans (Arm.reserve_exact F ha).le,
    h.affordable,h.small⟩

theorem configured (hf : Fit F) (he : F.ends = b.ends) (hb : b.hi ≤ 1/12)
    (h : Ready l b Q Δ P D (thin F b ξ) M)
    (hL : M.loss = fineLoss F ξ) (hc : ticket l b C A Δ ξ ≤ M.cost) :
    (∃ t, Patch.Raw.Configured M 96 t l b cold C A Δ) ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → M.radius*s ≤ 1 → ∃ B : ℝ,
      ∀ (p : Grade.Raw l b cold C A Δ) {I : Type} (u : I → Atlas.Space) (v : Finset I),
        Pressure.Convolution.Raw.Priced p M u s v B := by
  have hm : mark l cold ≤ M.mark := by
    rw [h.mark_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (thin F b ξ).nonneg)
      (div_pos (markPrice_pos F.ratio.property) (zero_lt_one.trans_le l.one)).le
  obtain ⟨hs,hp⟩ := Plane.fund _ _ _ _ _ _ hf he M h.radius hL hm hc
  obtain ⟨t,ht⟩ := Patch.tiny M hf
  have hr : (96:ℝ) = 4*M.radius := by rw [h.radius]; norm_num
  have hg := h.geometry
  rw [← hr] at hg
  exact ⟨⟨t,⟨hf,Patch.small he hb,ht,hg.pos,hr.le⟩,hr,hg,arm h,hs⟩,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Pace
end
