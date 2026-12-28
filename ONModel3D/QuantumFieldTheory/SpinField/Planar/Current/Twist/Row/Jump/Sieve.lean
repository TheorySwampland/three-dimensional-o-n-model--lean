module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! Keep the sites whose ordinary remaining mass to the full box
exceeds a fixed fraction. An index retained in any translated
window then belongs to a common set with controlled weighted rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal.Length.Weak.Lower (bad)
open NonGaussian (betaChi)
open NonGaussian.Bridge (response)

variable {I E : Type} [Fintype I] [Fintype E]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    {β c C : ℝ} {s t : ℕ} {Z : Finset Site} {w : Site → ℝ}

def kept (s : ℕ) (m : ℝ) (D : Finset Site) : Finset Site :=
  D.filter (fun i => m ≤ ∑ j ∈ box (3*s), response G q (P i) (P j))

theorem kept_sub (s : ℕ) (m : ℝ) (D : Finset Site) : kept G q P s m D ⊆ D :=
  Finset.filter_subset _ _

theorem kept_mono {D D' : Finset Site} (h : D ⊆ D') (s : ℕ) (m : ℝ) :
    kept G q P s m D ⊆ kept G q P s m D' := by
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h hi,he⟩

theorem discarded (s : ℕ) (m : ℝ) (D : Finset Site) :
    D \ kept G q P s m D = bad G q P D s m := by
  ext i
  by_cases hi : i ∈ D <;> simp [kept,bad,hi,not_le]

def full (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (β : ℝ) (s : ℕ) : Prop := ∀ i ∈ box (3*s), ∀ j ∈ box (3*s),
      response G q (P i) (P j) ≤ 2 * spinTwoPoint (XY.freeState β) (j-i)

theorem full_row (hβ : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (hr : full G q P β s)
    (i : Site) (hi : i ∈ box (3*s)) :
    ∑ j ∈ box (3*s), response G q (P i) (P j) ≤ 72*slidingConstant*X β s := by
  have he : (∑ j ∈ box (3*s), response G q (P i) (P j)) ≤ 2 * X β (6*s) := by
    change _ ≤ 2 * ∑ j ∈ box (6*s), spinTwoPoint (XY.freeState β) j
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun j => j-i)
      (fun _ _ _ _ h => sub_left_inj.mp h) ?_ (hr i hi)
      (fun _ _ _ => mul_nonneg zero_le_two ((free_regular hβ).nonneg _))
    refine Finset.image_subset_iff.mpr fun j hj => mem_box_iff.mpr ?_
    have hy := rad_add_le j (-i)
    rw [rad_neg, ← sub_eq_add_neg] at hy
    have h₁ := mem_box_iff.mp hi
    have h₂ := mem_box_iff.mp hj
    omega
  refine he.trans ((mul_le_mul_of_nonneg_left
    (scale hβ hs (by decide : 1 ≤ 6)) zero_le_two).trans_eq ?_)
  push_cast
  ring

theorem loaded_row (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : t ≤ s)
    (hC : 1 ≤ C) (hr : full G q P β s) {U : Site → Finset Site} {A : Finset Site}
    (ha : A ⊆ box (3*s)) (hu : ∀ z ∈ Z, U z ⊆ A) (hd : ∀ z ∈ Z, U z ⊆ tile t z)
    (hw : ∀ z ∈ Z, 0 ≤ w z) (hl : ∀ z ∈ Z, w z ≤ ((box (3*t)).card:ℝ)⁻¹)
    (hw' : (∑ z ∈ Z, w z) ≤ C*((s:ℝ)/t)) (i : Site) (hi : i ∈ A) :
    ∑ j ∈ A, load Z U w j * response G q (P i) (P j) ≤
      fee (343*C) * ((s:ℝ)/t)^(2/3:ℝ) * X β t := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hC' : 1 ≤ 343*C := by linarith
  have hK : 1 ≤ (s:ℝ)/t := (one_le_div hp).mpr (Nat.cast_le.mpr hs)
  refine sparse hβ (zero_le_one.trans hC') ht hK (fun j _ => load_nonneg Z U w hw j)
    (fun j _ => (tile_load hd hl j).trans hC') ?_ (fun j hj => hr i (ha hi) j (ha hj))
  have hn : ∀ z ∈ Z, ((U z).card:ℝ) ≤ 343 * (t:ℝ)^3 := by
    intro z hz
    refine (Nat.cast_le.mpr (Finset.card_le_card (hd z hz))).trans ?_
    rw [tile_card]
    exact (tile_size ht).2
  exact (load_bound Z U w hu hw hn).trans
    ((mul_le_mul_of_nonneg_right hw' (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
