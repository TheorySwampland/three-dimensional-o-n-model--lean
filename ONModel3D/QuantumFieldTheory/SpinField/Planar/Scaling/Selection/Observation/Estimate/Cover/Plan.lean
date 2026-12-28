module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Length

/-! The partition is common to all word lengths. Its local scalar
coefficient is free on every shell. A nearest-center choice allocates
the part of the velocity outside the flat neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset

abbrev Template := ℤ → Channel → Site → ℝ
abbrev Flow (n : ℕ) := (Fin n → Site) → Fin 3 → Site → ℝ

def shell (a : Spacing) (m M : ℕ) (b : Template) (d : ℤ) (c : Channel) : Shell a where
  r := radius a d
  radius := le_max_left _ _
  offsets := offsets a m M d
  inside := inside a m M d
  length := length a d c
  pos := length_pos a d c
  w _ := length a d c
  bound _ _ := le_of_eq (abs_of_pos (length_pos ..))
  b := b d c

def partition (a : Spacing) (m M : ℕ) (b : Template) : Partition a where
  levels := levels a m M
  shell k := shell a m M b (unpack k).1 (unpack k).2
  channel k := (unpack k).2
  anchor _ := id

variable {n : ℕ} {x : Fin n → Site} {i : Fin n} {a : Spacing} {m H M : ℕ}
    {y z : Site} {v : Flow n}

def closest (hn : 0 < n) (x : Fin n → Site) (y : Site) : Fin n :=
  (exists_min_image univ (fun i => ‖y - x i‖) ⟨⟨0,hn⟩,mem_univ _⟩).choose

theorem closest_le (hn : 0 < n) (x : Fin n → Site) (y : Site) (i : Fin n) :
    ‖y - x (closest hn x y)‖ ≤ ‖y - x i‖ :=
  (exists_min_image univ (fun i => ‖y - x i‖)
    ⟨⟨0,hn⟩,mem_univ _⟩).choose_spec.2 i (mem_univ i)

theorem Layout.closest_eq (p : Layout m H M x) (hn : 0 < n) (hy : y - x i ∈ box H) :
    closest hn x y = i :=
  p.unique (box_le (Nat.le_succ H) (mem_box_norm.mpr
    ((closest_le hn x y i).trans (mem_box_norm.mp hy)))) (box_le (Nat.le_succ H) hy)

def mask (a : Spacing) (m M : ℕ) (hn : 0 < n) (v : Flow n) : Insertion.Mask n :=
  fun x j k z =>
    if closest hn x (x j + z) = j then
      term a (cut m M x) (v x) (unpack k).2 (x j + z) /
        length a (unpack k).1 (unpack k).2
    else 0

def window (a : Spacing) (m M : ℕ) (hM : 0 < M) (hn : 0 < n) (v : Flow n) : Window n where
  χ := cut m M
  finite := cut_finite m hM
  v := v
  mask := mask a m M hn v

theorem Layout.mask_near (p : Layout m H M x) (hv : Plateau a H x (v x)) (hn : 0 < n)
    (i : Fin n) (k : ℕ) (hz : z ∈ box H) :
    mask a m M hn v x i k z =
      model a m (unpack k).2 z / length a (unpack k).1 (unpack k).2 := by
  have h : x i + z - x i ∈ box H := by simpa using hz
  rw [mask,ite_eq_left (p.closest_eq hn h),p.translated hv h,add_sub_cancel_left]

theorem mask_mul (a : Spacing) (m M : ℕ) (hn : 0 < n) (v : Flow n) (x : Fin n → Site)
    (i : Fin n) (k : ℕ) (y : Site) :
    length a (unpack k).1 (unpack k).2 * mask a m M hn v x i k (y - x i) =
      if closest hn x y = i then term a (cut m M x) (v x) (unpack k).2 y else 0 := by
  rw [mask,add_sub_cancel]
  split
  · rw [mul_div_cancel₀ _ (length_pos ..).ne']
  · rw [mul_zero]

theorem mask_nonzero (hn : 0 < n) {k : ℕ} (h : mask a m M hn v x i k z ≠ 0) :
    closest hn x (x i + z) = i := by
  by_contra he
  exact h (ite_eq_right he)

theorem mask_distance (hn : 0 < n) {k : ℕ} (h : mask a m M hn v x i k z ≠ 0)
    (j : Fin n) : ‖z‖ ≤ ‖x i + z - x j‖ := by
  have hu := closest_le hn x (x i + z) j
  rwa [mask_nonzero hn h,add_sub_cancel_left] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
