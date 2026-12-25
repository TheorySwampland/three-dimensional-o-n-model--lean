module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Scatter

/-! The cells of side `2 ^ (-g)` and the thin tubes made of them. The tube of scale `q` has
width `2 ^ (-2 q)` and length `2 ^ (-q)`, and the tubes of one scale are a partition,
non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Tube (gap IsTube Setting)

/-- The cells are numbered by the points of the lattice. -/
abbrev Cell := Fin 3 → ℤ

/-- The side of a cell. -/
def side (g : ℕ) : ℝ := (1 / 2) ^ g

theorem side_pos (g : ℕ) : 0 < side g := by rw [side]; positivity

/-- The sides of a tube in cells. -/
def extent (g q : ℕ) (k : Fin 3) : ℕ := if k = 2 then 2 ^ (g - q) else 2 ^ (g - 2 * q)

/-- The tube of scale `q` which contains the cell. -/
def tile (g q : ℕ) (x : Cell) (k : Fin 3) : Finset ℤ :=
  Ico (x k / extent g q k * extent g q k) (x k / extent g q k * extent g q k + extent g q k)

def tube (g q : ℕ) (x : Cell) : Finset Cell := Fintype.piFinset (tile g q x)

variable {g q q' : ℕ} {x y z : Cell}

theorem extent_pos (g q : ℕ) (k : Fin 3) : 0 < extent g q k := by
  rw [extent]; split_ifs <;> positivity

theorem mem_tile {k : Fin 3} {a : ℤ} :
    a ∈ tile g q x k ↔ a / extent g q k = x k / extent g q k := by
  have h : (0 : ℤ) < extent g q k := by exact_mod_cast extent_pos g q k
  rw [tile, mem_Ico, eq_comm (a := a / _), Int.ediv_eq_iff_of_pos h |> eq_comm.trans]

theorem mem_tube : y ∈ tube g q x ↔ ∀ k, y k / extent g q k = x k / extent g q k := by
  rw [tube, Fintype.mem_piFinset]
  exact forall_congr' fun k => mem_tile

theorem self_mem_tube : x ∈ tube g q x := mem_tube.mpr fun _ => rfl

theorem tube_eq (h : y ∈ tube g q x) : tube g q y = tube g q x := by
  ext z
  rw [mem_tube, mem_tube]
  exact forall_congr' fun k => by rw [mem_tube.mp h k]

theorem extent_dvd (h : q ≤ q') (k : Fin 3) : extent g q' k ∣ extent g q k := by
  rw [extent, extent]
  split_ifs <;> exact pow_dvd_pow 2 (by omega)

theorem tube_mono (h : q ≤ q') : tube g q' x ⊆ tube g q x := fun y hy => by
  rw [mem_tube] at hy ⊢
  intro k
  obtain ⟨m, hm⟩ := extent_dvd (g := g) h k
  have h1 (a : ℤ) : a / (extent g q k : ℤ) = a / (extent g q' k : ℤ) / (m : ℤ) := by
    rw [hm]
    push_cast
    exact (Int.ediv_ediv_of_nonneg (Nat.cast_nonneg _)).symm
  rw [h1, h1, hy k]

theorem isTube_tile (h : 2 * q ≤ g) (x : Cell) : IsTube (tile g q x) (2 ^ (g - 2 * q)) q where
  pos := Nat.one_le_two_pow
  first := by simp [tile, extent]
  second := by simp [tile, extent]
  third := by
    have : g - q = q + (g - 2 * q) := by omega
    simp [tile, extent, this, pow_add]

theorem extent_le (g q : ℕ) (k : Fin 3) : extent g q k ≤ 2 ^ (g - q) := by
  rw [extent]
  split_ifs
  · exact le_rfl
  · exact Nat.pow_le_pow_right two_pos (by omega)

theorem gap_tube (hy : y ∈ tube g q x) (hz : z ∈ tube g q x) : gap y z < 2 ^ (g - q) := by
  have h (k : Fin 3) : (z k - y k).natAbs < 2 ^ (g - q) := by
    have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hy k)
    have h2 := mem_Ico.mp (Fintype.mem_piFinset.mp hz k)
    have h3 := extent_le g q k
    omega
  rw [gap]
  exact max_lt (h 0) (max_lt (h 1) (h 2))

/-- The error for the scales between `a` and `b`. -/
def loss (a b : ℕ) : ℝ := (1 / 2) ^ a + 2 * (2 * b - a + 1) / a ^ 2

/-- The tubes of the marks around one cell. -/
theorem setting {V : Type*} {w : V → ℕ} {a b : ℕ} (ha : 1 ≤ a) (hw : ∀ v, a ≤ w v ∧ w v ≤ b)
    (hab : a ≤ b) (hg : 2 * b ≤ g) (x : Cell) :
    Setting (fun v => tile g (w v) x) (fun v => 2 ^ (g - 2 * w v)) w (side g) a ((1 / 2) ^ a)
      (2 ^ (g - 2 * b)) (2 * b - a) where
  tube v := isTube_tile (by linarith [(hw v).2]) x
  scale := side_pos g
  log := by exact_mod_cast ha
  log_le v := by
    have : (a : ℝ) ≤ w v := by exact_mod_cast (hw v).1
    linarith
  width := Nat.one_le_two_pow
  width_le v := Nat.pow_le_pow_right two_pos (by have := (hw v).2; omega)
  small := pow_le_one₀ (by norm_num) (by norm_num)
  reach := by
    push_cast
    rw [← pow_add, side]
    have h1 : 2 * b - a + (g - 2 * b) = g - a := by omega
    have h2 : (1 / 2 : ℝ) ^ g = (1 / 2) ^ a * (1 / 2) ^ (g - a) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, h2, mul_assoc, ← mul_pow]
    norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
