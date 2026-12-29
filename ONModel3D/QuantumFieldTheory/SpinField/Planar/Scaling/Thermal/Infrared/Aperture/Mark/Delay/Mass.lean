module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Spin

/-! Control the total mass of all unrestricted endpoints at their
row normalization. The longer row estimate uses only sliding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Contact (unit window word word_total)
open Threshold (axial)
open Critical (slidingConstant slidingConstant_pos)
variable {C : ℝ} {j : ℕ}

private theorem total_row
    (N j : ℕ) (a : Site) (ha : a ∈ box (2^j)) :
    (∑ b ∈ box (2^j), ∑' w, word (Length.in_band τ.property).1.le N (a,b) w) ≤
      ENNReal.ofReal (boxSum ν (2*2^j)) := by
  have hr (b : Site) : (∑' w, word (Length.in_band τ.property).1.le N (a,b) w) ≤
      ENNReal.ofReal (twoPoint ν (b-a)) := by
    rw [word_total,freeResponse]
    split
    · rename_i h
      exact ENNReal.ofReal_le_ofReal (Length.Arrival.response_le (Length.in_band τ.property).1.le le_rfl
        (⟨a,h.1⟩ : ↥(box N)) ⟨b,h.2⟩)
    simp
  refine (Finset.sum_le_sum fun b _ => hr b).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Length.Return.Active.band τ).twoPoint_nonneg _]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum_of_injOn (fun b : Site => b-a)
    (fun _ _ _ _ h => sub_left_inj.mp h) ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => (Length.Return.Active.band τ).twoPoint_nonneg _)
  intro z hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_two,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hb)
    (Critical.mem_box_norm.mp ha))

theorem total (hb : Bounds) (h : (2:ℝ)^j * m τ ≤ 1) (N : ℕ) :
    ENNReal.ofReal (unit ν j) *
      (∑ e ∈ window j, ∑' w, word (Length.in_band τ.property).1.le N e w) ≤
      ENNReal.ofReal (4 * slidingConstant * hb.c⁻¹) := by
  rw [Contact.window,Finset.sum_product]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ (total_row τ N j)) _).trans ?_
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (unit_pos τ _).le]
  apply ENNReal.ofReal_le_ofReal
  have hax := (Length.Return.Active.band τ).axial_pos (2^j)
  have hcard : 0 < ((box (2^j)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have h₁ := hb.density τ τ.property (2^j) (one_le_pow₀ one_le_two) (by simpa using h)
  have h₂ := Length.Arrival.row_size (Length.in_band τ.property)
    (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^j) le_rfl
  have hu := (div_le_iff₀ hcard).mp (h₂.trans
    (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hb.hc).mpr h₁)
      (mul_pos (by norm_num) slidingConstant_pos).le))
  rw [unit,Contact.window,Finset.card_product,Nat.cast_mul,inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hu hcard.le).trans_eq (by
    change _ * (_ * (_ * axial ν (2^j)) * _) = _
    ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
