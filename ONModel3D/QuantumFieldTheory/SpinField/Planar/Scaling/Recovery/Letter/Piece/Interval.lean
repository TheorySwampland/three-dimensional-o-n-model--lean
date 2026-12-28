module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window.Region

/-! Two nested subdivisions of each odd tile. Coordinates are
normalized by the exact odd width. Half-open intervals assign
every boundary site to a unique subcell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open MeasureTheory StatisticalMechanics Stress.Fixed.Construction.Mesh.Root

abbrev Index (q : ℕ) := Fin 3 → Fin q
abbrev Position := Fin 3 → ℝ

def Inside (p : Position) : Prop := ∀ k, p k ∈ Set.Ico (0 : ℝ) 1

def next {q : ℕ} (a : Index q) (p : Position) : Position :=
  fun k => q * p k - (a k).val

def position (c : Site) (L : ℕ) (i x : Site) : Position :=
  fun k => ((x k : ℝ) - Block.center c L i k) / Block.width L + 1/2

variable {q : ℕ} {a b : Index q} {p t : Position} {c x z i : Site} {L : ℕ} {d : ℝ}

theorem position_inside (h : x ∈ Block.tile c L i) : Inside (position c L i x) := by
  intro k
  have hp : 0 < (Block.width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos L)
  have hk := (norm_le_pi_norm (x - Block.center c L i) k).trans
    ((Block.mem_move_box ..).mp h)
  rw [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub,abs_le] at hk
  have hw : (Block.width L : ℝ) = 2 * L + 1 := by simp [Block.width]
  unfold position
  constructor
  · rw [← neg_le_iff_add_nonneg,le_div_iff₀ hp]
    linarith only [hw,hk.1]
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hp]
  linarith only [hw,hk.2]

theorem position_close (hd : 0 ≤ d)
    (h : ‖position c L i x - position c L i z‖ ≤ d) :
    ‖x - z‖ ≤ d * Block.width L := by
  have hp : 0 < (Block.width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos L)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd hp.le)).mpr fun k => ?_
  have hk := (norm_le_pi_norm _ k).trans h
  rw [Pi.sub_apply,Real.norm_eq_abs,position,position,add_sub_add_right_eq_sub,
    ← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hk
  rwa [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub]

theorem Inside.exists_next (hp : Inside p) (hq : 0 < q) :
    ∃ j : Index q, Inside (next j p) := by
  have hh : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have h (k) : 0 ≤ q * p k := mul_nonneg hh.le (hp k).1
  have he (k) : ⌊q * p k⌋₊ < q :=
    (Nat.floor_lt (h k)).mpr (mul_lt_of_lt_one_right hh (hp k).2)
  refine ⟨fun k => ⟨⌊q * p k⌋₊,he k⟩,fun k => ?_⟩
  change q * p k - (⌊q * p k⌋₊ : ℝ) ∈ Set.Ico (0 : ℝ) 1
  exact ⟨sub_nonneg.mpr (Nat.floor_le (h k)),by linarith only [Nat.lt_floor_add_one (q * p k)]⟩

theorem unique (ha : Inside (next a p)) (hb : Inside (next b p)) : a = b := by
  funext k
  apply Fin.ext
  have h (j : Index q) (hj : Inside (next j p)) : ⌊q * p k⌋₊ = (j k).val := by
    obtain ⟨hl,hr⟩ := hj k
    unfold next at hl hr
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (sub_nonneg.mp hl))).mpr
      ⟨sub_nonneg.mp hl,by linarith only [hr]⟩
  exact (h a ha).symm.trans (h b hb)

theorem unit_close (hp : Inside p) (ht : Inside t) : ‖p - t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [(hp k).1,(hp k).2,(ht k).1,(ht k).2]

theorem factor (a : Index q) (p t : Position) :
    ‖next a p - next a t‖ = (q : ℝ) * ‖p - t‖ := by
  have h : next a p - next a t = (q : ℝ) • (p - t) := by
    funext k
    simp only [next,Pi.sub_apply,sub_sub_sub_cancel_right,Pi.smul_apply,
      smul_eq_mul,mul_sub]
  rw [h,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem close (hq : 0 < q) (hp : Inside (next a p)) (ht : Inside (next a t)) :
    ‖p - t‖ ≤ (q : ℝ)⁻¹ := by
  have h := unit_close hp ht
  rw [factor] at h
  rwa [← one_div,le_div_iff₀ (Nat.cast_pos.mpr hq),mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
