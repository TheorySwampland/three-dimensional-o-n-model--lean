module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Collar
import Mathlib.Tactic.Linarith

/-! # Removing the vertical cutoff of a single-step test

Both buffer errors are paid by the same disk excess.
The comparison holds for each finite extension, so passage to an
infinite-depth limit needs convergence for only one fixed frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R t u q L : ℝ} {F : Frame}

def value (S : Finset Sweep.Site → ℝ) (F : Frame) (t : ℝ) :=
  price S F.band (F.lower ∪ extra F t) (F.upper ∪ extra (reverse F) t)

theorem difference (S : Finset Sweep.Site → ℝ) (h : Test F) (t : ℝ) :
    F.reading S - value S F t =
      charge S F.band F.lower (extra F t) +
        charge S F.band F.upper (extra (reverse F) t) := by
  have hm := h.regular.measurable
  rw [charge_eq S (F.window_band hm) (F.window_lower hm) (extra_window ..),
    charge_eq S (F.window_band hm) (F.window_upper hm) (extra_window ..),
    Frame.reading,value,price,price,union_assoc,union_assoc]
  ring

theorem error (hs : StripEntropy S b) (h : Test F) (ht : 8*F.R ≤ t) :
    F.reading S - value S F t ≤
      24*(F.e/F.R) * excess S (2*F.R) (16*F.R) := by
  have hm := h.regular.measurable
  have h₁ := single hs h.width h.positive h.thin ht (F.window_band hm)
    (F.window_lower hm) (low_core h) (low_range h)
  have h₂ := single hs (F := reverse F) h.width h.positive h.thin ht (F.window_band hm)
    (F.window_upper hm) (high_core h) (high_range h)
  rw [difference S h t]
  refine (add_le_add h₁ h₂).trans_eq ?_
  change 12*F.e/F.R * excess S (2*F.R) (16*F.R) +
    12*F.e/F.R * excess S (2*F.R) (16*F.R) = _
  ring

theorem of_limit (hs : StripEntropy S b) (h : Test F)
    {x : ℝ} (hx : Tendsto (value S F) atTop (𝓝 x)) :
    F.reading S ≤ x + 24*(F.e/F.R) * excess S (2*F.R) (16*F.R) := by
  refine ge_of_tendsto (hx.add_const _) ?_
  filter_upwards [eventually_ge_atTop (8*F.R)] with t ht
  exact sub_le_iff_le_add'.mp (error hs h ht)

theorem of_excess (hs : StripEntropy S b) {B : ℝ}
    (hh : ∀ r ∈ Ioc (0:ℝ) (2*L), excess S r (8*r) ≤ B)
    (h : ∀ F : Frame, Test F → D ≤ F.R → F.R ≤ L →
      ∃ x : ℝ, Tendsto (value S F) atTop (𝓝 x) ∧ x ≤ C*(1+B)*(F.e/F.R)) :
    BoundTo S ((C+24)*(1+B)) D L := by
  intro A ha hd hl
  obtain ⟨x,hx,he⟩ := h A ha hd hl
  have hr := ha.width
  have hb := hh _ (show 2*A.R ∈ Ioc (0:ℝ) (2*L) from
    ⟨mul_pos two_pos hr,mul_le_mul_of_nonneg_left hl (by norm_num)⟩)
  rw [show 8*(2*A.R) = 16*A.R by ring] at hb
  have hp := div_pos ha.positive hr
  refine (of_limit hs ha hx).trans ?_
  linarith only [he,mul_le_mul_of_nonneg_left hb hp.le,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth
end
