module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Definition

/-! The potential of four charged planes and its pairing with an even
function, non-gaussianity/reconnect/prefix.md, section
球壳和横向零动量的精确比较. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Finset Filter
open Infrared (step)
open Radial (lap rad slice step_apply mem_box_coord)
open Ratio (turn)

/-- The potential of the planes, one half for `|x 0| ≤ R` and zero for `|x 0| ≥ 2 R`. -/
def plate (R : ℕ) (x : Site) : ℝ :=
  (((2 * R - (x 0).natAbs : ℕ) : ℝ) - ((R - (x 0).natAbs : ℕ) : ℝ)) / (2 * R)

variable {R : ℕ} {x : Site}

theorem plate_congr {y : Site} (h : x 0 = y 0) : plate R x = plate R y := by
  rw [plate, plate, h]

theorem plate_one (hR : 0 < R) (h : (x 0).natAbs ≤ R) : plate R x = 1 / 2 := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  rw [plate, Nat.cast_sub h, Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

theorem plate_zero (h : 2 * R ≤ (x 0).natAbs) : plate R x = 0 := by
  rw [plate, Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (by omega)]
  simp

theorem plate_nonneg (R : ℕ) (x : Site) : 0 ≤ plate R x := by
  refine div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ?_)) (by positivity)
  omega

theorem plate_le (hR : 0 < R) (x : Site) : plate R x ≤ 1 / 2 := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  rw [plate, div_le_iff₀ (by positivity)]
  have h : 2 * R - (x 0).natAbs ≤ R + (R - (x 0).natAbs) := by omega
  have h' : ((2 * R - (x 0).natAbs : ℕ) : ℝ) ≤ R + ((R - (x 0).natAbs : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

/-- The charge of the planes. -/
theorem lap_plate (hR : 0 < R) (x : Site) : lap (plate R) x =
    ((if (x 0).natAbs = R then 1 else 0) - if (x 0).natAbs = 2 * R then 1 else 0) / (2 * R) := by
  have hz (k : Fin 3) (hk : k ≠ 0) : plate R (x + step k) = plate R x ∧
      plate R (x - step k) = plate R x :=
    ⟨plate_congr (by simp [step_apply, hk.symm]), plate_congr (by simp [step_apply, hk.symm])⟩
  have hp : (x + step 0) 0 = x 0 + 1 := by simp [step_apply]
  have hm : (x - step 0) 0 = x 0 - 1 := by simp [step_apply]
  rw [lap, Fin.sum_univ_three, (hz 1 (by decide)).1, (hz 1 (by decide)).2, (hz 2 (by decide)).1,
    (hz 2 (by decide)).2]
  simp only [plate, hp, hm]
  generalize x 0 = t
  have key (A : ℕ) (hA : 0 < A) : 2 * ((A - t.natAbs : ℕ) : ℤ) - ((A - (t+1).natAbs : ℕ) : ℤ) -
      ((A - (t-1).natAbs : ℕ) : ℤ) = (if t = 0 then 2 else 0) - if t.natAbs = A then 1 else 0 := by
    split_ifs <;> omega
  have h1 : (2 * ((R - t.natAbs : ℕ) : ℝ) - ((R - (t+1).natAbs : ℕ) : ℝ) -
      ((R - (t-1).natAbs : ℕ) : ℝ)) = (if t = 0 then 2 else 0) - if t.natAbs = R then 1 else 0 := by
    exact_mod_cast key R hR
  have h2 : (2 * ((2 * R - t.natAbs : ℕ) : ℝ) - ((2 * R - (t+1).natAbs : ℕ) : ℝ) -
      ((2 * R - (t-1).natAbs : ℕ) : ℝ)) =
      (if t = 0 then 2 else 0) - if t.natAbs = 2 * R then 1 else 0 := by
    exact_mod_cast key (2 * R) (by omega)
  linear_combination (h2 - h1) / (2 * R)

/-- A square of transverse sites. -/
def patch (M : ℕ) : Finset (ℤ × ℤ) := Icc (-(M:ℤ)) M ×ˢ Icc (-(M:ℤ)) M

theorem tendsto_patch : Tendsto patch atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun m n hmn y hy => ?_) fun y => ?_
  · simp only [patch, mem_product, mem_Icc] at hy ⊢
    omega
  · refine ⟨y.1.natAbs + y.2.natAbs, ?_⟩
    simp only [patch, mem_product, mem_Icc]
    omega

theorem sum_layer {u : Site → ℝ} (hu : ∀ x, u (turn x) = u x) {r M : ℕ} (hr : 0 < r)
    (hM : r ≤ M) : ∑ x ∈ box M, (if (x 0).natAbs = r then u x else 0) =
      2 * ∑ y ∈ patch M, u (slice r y) := by
  have hs (x : Site) : (if (x 0).natAbs = r then u x else 0) =
      (if x 0 = r then u x else 0) + if x 0 = -(r:ℤ) then u x else 0 := by
    split_ifs <;> first | omega | simp
  have h1 : ∑ x ∈ box M with x 0 = (r:ℤ), u x = ∑ y ∈ patch M, u (slice r y) := by
    refine sum_nbij' (fun x => (x 1, x 2)) (slice r) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have := mem_box_coord.mp (mem_filter.mp hx).1
      simp only [patch, mem_product, mem_Icc]
      exact ⟨this 1, this 2⟩
    · intro y hy
      simp only [patch, mem_product, mem_Icc] at hy
      refine mem_filter.mpr ⟨mem_box_coord.mpr fun k => ?_, rfl⟩
      fin_cases k
      · change -(M:ℤ) ≤ (r:ℤ) ∧ (r:ℤ) ≤ M
        omega
      · exact hy.1
      · exact hy.2
    · intro x hx
      have := (mem_filter.mp hx).2
      ext k
      fin_cases k
      · exact this.symm
      · rfl
      · rfl
    · exact fun _ _ => rfl
    · intro x hx
      have := (mem_filter.mp hx).2
      congr 1
      ext k
      fin_cases k
      · exact this
      · rfl
      · rfl
  have ht (x : Site) : turn x 0 = -x 0 := by simp [turn]
  have ht' (x : Site) (k : Fin 3) (hk : k ≠ 0) : turn x k = x k := by simp [turn, hk]
  have htt (x : Site) : turn (turn x) = x := by
    ext k
    by_cases hk : k = 0
    · rw [hk, ht, ht, neg_neg]
    · rw [ht' _ k hk, ht' _ k hk]
  have hb {x : Site} (hx : x ∈ box M) : turn x ∈ box M := by
    rw [mem_box_coord] at hx ⊢
    intro k
    by_cases hk : k = 0
    · have := hx 0
      rw [hk, ht]
      omega
    · rw [ht' _ k hk]
      exact hx k
  have h2 : ∑ x ∈ box M with x 0 = -(r:ℤ), u x = ∑ x ∈ box M with x 0 = (r:ℤ), u x := by
    refine sum_nbij' turn turn ?_ ?_ (fun x _ => htt x) (fun x _ => htt x) fun x _ => (hu x).symm
    · intro x hx
      obtain ⟨h3, h4⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hb h3, by rw [ht, h4, neg_neg]⟩
    · intro x hx
      obtain ⟨h3, h4⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hb h3, by rw [ht, h4]⟩
  rw [sum_congr rfl fun x _ => hs x, sum_add_distrib, ← sum_filter, ← sum_filter, h2, h1, two_mul]

/-- The pairing of the planes with an even function on a cube. -/
theorem plate_sum {u : Site → ℝ} (hu : ∀ x, u (turn x) = u x) (hR : 0 < R) {M : ℕ}
    (hM : 2 * R ≤ M) : ∑ x ∈ box M, lap (plate R) x * u x =
      (∑ y ∈ patch M, (u (slice R y) - u (slice (2 * R) y))) / R := by
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have h (x : Site) : lap (plate R) x * u x =
      ((if (x 0).natAbs = R then u x else 0) - if (x 0).natAbs = 2 * R then u x else 0) /
        (2 * R) := by
    rw [lap_plate hR]
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => h x, ← sum_div, sum_sub_distrib, sum_layer hu hR (by omega),
    sum_layer hu (by omega : 0 < 2 * R) hM, sum_sub_distrib]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
