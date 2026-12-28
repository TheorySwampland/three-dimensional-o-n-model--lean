module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell

/-! Each half-open projection cell lies between the open and the
closed physical cube of the same radius. This describes the support
of smooth approximations, including cells on a tile boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Piece (Row Index Position)
open scoped Classical

def half : Position := fun _ => 1/2

def radius (q r : ℕ) : ℝ := 1/2 / r / q

def back {q : ℕ} (a : Index q) (p : Position) : Position :=
  fun k => (p k + (a k).val) / q

def center {q r : ℕ} (j : Row q r) := back j.1 (back j.2 half) - half

def point (c : Site) (L : ℕ) (i x : Site) : Position :=
  (width L : ℝ)⁻¹ • embed (x - Block.center c L i)

def Interior (p : Position) : Prop := ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1

variable {q r L : ℕ} {p : Position} {c i x : Site} {j : Row q r}

theorem radius_pos (hq : 0 < q) (hr : 0 < r) : 0 < radius q r := by
  unfold radius
  positivity

theorem undo (hq : 0 < q) (a : Index q) (p : Position) : Piece.next a (back a p) = p := by
  funext k
  rw [Piece.next,back,mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne',add_sub_cancel_right]

theorem distance (hq : 0 < q) (hr : 0 < r) (j : Row q r) (p : Position) :
    ‖Piece.next j.2 (Piece.next j.1 (p + half)) - half‖ =
      (r : ℝ) * (q * ‖p - center j‖) := by
  have he : Piece.next j.2 (Piece.next j.1 (center j + half)) = half := by
    rw [center,sub_add_cancel,undo hq,undo hr]
  nth_rw 2 [← he]
  rw [Piece.factor,Piece.factor,add_sub_add_right_eq_sub]

theorem interior_next (a : Index q) (h : Interior (Piece.next a p)) : Interior p := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (a 0).pos
  intro k
  obtain ⟨h₁,h₂⟩ := h k
  unfold Piece.next at h₁ h₂
  constructor
  · exact pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt (sub_pos.mp h₁)) hq.le
  have hu : ((a k).val : ℝ) + 1 ≤ q := by exact_mod_cast (a k).isLt
  exact (mul_lt_mul_iff_right₀ hq).mp (by rw [mul_one]; linarith only [h₂,hu])

theorem interior_both (hq : 0 < q) (hr : 0 < r)
    (hp : ‖p - center j‖ < radius q r) :
    Interior (Piece.next j.2 (Piece.next j.1 (p + half))) := by
  rw [radius,lt_div_iff₀ (Nat.cast_pos.mpr hq),lt_div_iff₀ (Nat.cast_pos.mpr hr),
    mul_comm _ (r : ℝ),mul_comm _ (q : ℝ),← distance hq hr] at hp
  intro k
  have h := (norm_le_pi_norm _ k).trans_lt hp
  rw [Pi.sub_apply,half,Real.norm_eq_abs,abs_lt] at h
  constructor <;> linarith only [h.1,h.2]

theorem interior_tile (hq : 0 < q) (hr : 0 < r)
    (hp : ‖p - center j‖ < radius q r) : ‖p‖ < 1/2 := by
  have h := interior_next j.1 (interior_next j.2 (interior_both hq hr hp))
  refine (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)).mpr fun k => ?_
  obtain ⟨hl,hu⟩ := h k
  rw [Pi.add_apply,half] at hl hu
  rw [Real.norm_eq_abs,abs_lt]
  constructor <;> linarith only [hl,hu]

theorem position_eq (c : Site) (L : ℕ) (i x : Site) :
    Piece.position c L i x = point c L i x + half := by
  funext k
  change ((x k : ℝ) - Block.center c L i k) / width L + 1/2 =
    (width L : ℝ)⁻¹ * ((x k - Block.center c L i k : ℤ) : ℝ) + 1/2
  rw [Int.cast_sub,div_eq_inv_mul]

theorem point_mem (hp : ‖point c L i x‖ < 1/2) : x ∈ Block.tile c L i := by
  have hw : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  obtain ⟨k,hk⟩ := Stiffness.Twist.norm_eq_natCast (x - Block.center c L i)
  rw [point,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hw).le,
    Stress.Fixed.Construction.Mesh.Height.embed_norm,hk,inv_mul_lt_iff₀ hw,
    ← mul_div_assoc,mul_one,lt_div_iff₀ (by norm_num)] at hp
  have h : k*2 < width L := by exact_mod_cast hp
  rw [Block.tile,Block.mem_move_box,hk]
  exact Nat.cast_le.mpr (by unfold width at h; omega)

theorem inside (hq : 0 < q) (hr : 0 < r)
    (hp : ‖point c L i x - center j‖ < radius q r) : x ∈ Piece.cell c L i j := by
  have hu := interior_both hq hr hp
  have hv := interior_next j.2 hu
  have ht := point_mem (interior_tile hq hr hp)
  rw [← position_eq] at hu hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,fun k =>
    ⟨(hv k).1.le,(hv k).2⟩⟩,fun k => ⟨(hu k).1.le,(hu k).2⟩⟩

theorem enclosed (hq : 0 < q) (hr : 0 < r) (hx : x ∈ Piece.cell c L i j) :
    ‖point c L i x - center j‖ ≤ radius q r := by
  rw [radius,le_div_iff₀ (Nat.cast_pos.mpr hq),le_div_iff₀ (Nat.cast_pos.mpr hr),
    mul_comm _ (r : ℝ),mul_comm _ (q : ℝ),← distance hq hr,← position_eq]
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun k => ?_
  obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp hx).2 k
  rw [Pi.sub_apply,half,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hl,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
