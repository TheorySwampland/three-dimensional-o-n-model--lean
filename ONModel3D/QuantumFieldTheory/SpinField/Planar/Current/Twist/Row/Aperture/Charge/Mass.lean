module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region

/-! In the magnetic normalization the unrestricted ordinary bridges
have bounded total mass. This pays for all centers near an endpoint
without a separation assumption there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open NonGaussian Threshold Bridge
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact (unit unit_pos window word word_total)
open scoped ENNReal Classical

variable {ν : State} {p A : ℝ}

private theorem total_row (hν : IsFreeBoundaryState betaChi ν)
    (N j : ℕ) (a : Site) (ha : a ∈ box (2^j)) :
    (∑ b ∈ box (2^j), ∑' w, word betaChi_pos.le N (a,b) w) ≤
      ENNReal.ofReal (boxSum ν (2*2^j)) := by
  have hr (b : Site) : (∑' w, word betaChi_pos.le N (a,b) w) ≤
      ENNReal.ofReal (twoPoint ν (b-a)) := by
    rw [word_total,freeResponse]
    split
    · rename_i h
      exact ENNReal.ofReal_le_ofReal (response_le_twoPoint hν le_rfl
        (⟨a,h.1⟩ : ↥(box N)) ⟨b,h.2⟩)
    simp
  refine (Finset.sum_le_sum fun b _ => hr b).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => twoPoint_nonneg hν _]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum_of_injOn (fun b : Site => b-a)
    (fun _ _ _ _ h => sub_left_inj.mp h) ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => twoPoint_nonneg hν _)
  intro z hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_two,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hb)
    (Critical.mem_box_norm.mp ha))

theorem total (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R) :
    ∃ C : ℝ, 0 < C ∧ ∀ N j : ℕ, ENNReal.ofReal (unit ν j) *
      (∑ e ∈ window j, ∑' w, word betaChi_pos.le N e w) ≤ ENNReal.ofReal C := by
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hg ⊢
  obtain ⟨C,hC,hu⟩ := Saving.Window.density hp hA hg
  refine ⟨C,zero_lt_one.trans_le hC,fun N j => ?_⟩
  rw [window,Finset.sum_product]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _
    (total_row free_at_chi N j)) _).trans ?_
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (unit_pos free_at_chi _).le]
  apply ENNReal.ofReal_le_ofReal
  have hax := axial_pos free_at_chi (2^j)
  have hb : 0 < ((box (2^j)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  rw [unit,window,Finset.card_product,Nat.cast_mul,inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hu j) hb.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
