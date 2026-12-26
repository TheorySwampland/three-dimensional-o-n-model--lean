module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Grid

/-! The finite list of codes that can carry a nonzero mark weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {B g W R k K : ℕ} {ε b : ℝ} {A : Layout B f} {r : Fin n → Fin B}
  {z : Tag f n → Mark}

variable {p : ℤ} {d : ℕ} {o x y : Site}

theorem neighbor (p : ℤ) (hW : 1 ≤ W) (hd : d ≤ W) (h : y ∈ cell o d x) :
    index p W y - index p W x ∈ Table.Smooth.box 1 := by
  have hpos : 0 < (W:ℤ) := by omega
  have hh (x y : Site) (hxy : y ∈ cell o d x) (c : Fin 3) :
      index p W y c < index p W x c + 2 := by
    have hv : axis p c + W * index p W x c ≤ x c ∧
        x c ≤ axis p c + W * index p W x c + (W - 1) := (grid_interval hW).2 rfl
    have hu : y c - x c < (W:ℤ) :=
      (abs_lt.1 (cell_dist hxy c)).2.trans_le (by exact_mod_cast hd)
    exact (Int.ediv_lt_iff_lt_mul hpos).2 (by linarith)
  refine Cumulant.Model.mem_box.2 fun c => ?_
  rw [Pi.sub_apply, abs_le]
  have h₁ := hh x y h c
  have h₂ := hh y x (mem_cell_symm h) c
  omega

def height (A : Layout B f) (R W : ℕ) (a : Tag f n) : ℕ :=
  if a ∈ A.except n then span R W else 2

def extras (A : Layout B f) (K : ℕ) : Tag f n → Finset (Site × ℤ) :=
  Sum.elim (fun e => Table.Smooth.box (A.c e) ×ˢ {0})
    (fun _ => Table.Smooth.box 1 ×ˢ Icc (-(K:ℤ)) K)

/-- A first box, the relative position of the second end, and the common shift. -/
def options (A : Layout B f) (K R W : ℕ) (a : Tag f n) : Finset Mark :=
  grid (height A R W a) (span R W) ×ˢ extras A K a

theorem fine_grid (h : A.Good g W R k K ε b) (hW : 1 ≤ W) {e : Fin f} (hx : x ∈ A.V e) :
    index A.p W x ∈ grid (height A R W (Sum.inl e : Tag f n)) (span R W) := by
  have he : (Sum.inl e : Tag f n) ∈ A.except n ↔ e ∈ A.T := by simp [Layout.except]
  rw [height]
  by_cases ht : e ∈ A.T
  · rw [ite_eq_left (he.2 ht)]
    exact grid_mem hW ((h.exceptional e ht).2.2.1 hx) (by have := span_mul R hW; omega)
  · rw [ite_eq_right (mt he.1 ht)]
    exact grid_mem hW (h.layers.range _ ((h.ordinary e ht).2.2.1 hx))
      (Nat.mul_le_mul_left _ (h.layers.depth _).2)

theorem pack_mem (h : A.Good g W R k K ε b) (hW : 1 ≤ W) {a : Tag f n} {m : Mark}
    (hm : m ∈ A.domain K r a) (hc : A.coeff r a m ≠ 0) :
    pack A.p W a m ∈ options A K R W a := by
  rw [options, mem_product]
  cases a with
  | inl e =>
    have he : m ∈ fineSet (A.V e) := hm
    have hxy := (h.gram e).support m.1 m.2.1 hc
    exact ⟨fine_grid h hW (mem_product.1 he).1, mem_product.2
      ⟨Cumulant.Model.mem_box.2 fun c => (cell_dist hxy c).le, (mem_product.1 (mem_product.1 he).2).2⟩⟩
  | inr e =>
    have he : m ∈ coarseSet K (A.S (r e)) := hm
    have hk : A.E (r e) m.1 m.2.1 * A.a m.2.2 ≠ 0 := hc
    have hxy := (h.layers.projection h.shift.one_le (r e)).support m.1 m.2.1 (left_ne_zero_of_mul hk)
    have hh : height A R W (Sum.inr e : Tag f n) = 2 := by simp [height, Layout.except]
    rw [hh]
    exact ⟨grid_mem hW (h.layers.range _ (mem_product.1 he).1)
      (Nat.mul_le_mul_left _ (h.layers.depth _).2), mem_product.2
        ⟨neighbor _ hW ((h.layers.side_le _).trans (h.layers.depth _).2) hxy,
          (mem_product.1 (mem_product.1 he).2).2⟩⟩

theorem code_mem (h : A.Good g W R k K ε b) (hW : 1 ≤ W)
    (hz : z ∈ sample (A.domain K r) D) (hc : (∏ a ∈ D, A.coeff r a (z a)) ≠ 0) :
    code A.p W D z ∈ sample (options A K R W) D := by
  rw [mem_sample]
  constructor
  · intro a ha
    rw [code, paste, ite_eq_left ha]
    exact pack_mem h hW ((mem_sample.1 hz).1 _ ha) (fun he => hc (prod_eq_zero ha he))
  · intro a ha
    rw [code, paste, ite_eq_right ha]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
