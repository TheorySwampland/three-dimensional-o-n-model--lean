module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

/-! Balanced lattice digits are the existing odd-block tile indices.
A shift by a multiple of a depth leaves every lower digit unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band (Tree)

def ancestor (m : ℕ) (t : ℕ) (x : Site) : Site := (Block.index 0 m)^[t] x

def digit (m t : ℕ) (x : Site) : Site := (Tree.offset m (ancestor m t x)).val

def residue (m t : ℕ) (x : Site) : Site := x - (width m)^t • ancestor m t x

def radius (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => radius m t + (width m)^t*m

theorem ancestor_zero (m : ℕ) (x : Site) : ancestor m 0 x = x := rfl

theorem ancestor_succ (m t : ℕ) (x : Site) :
    ancestor m (t+1) x = Block.index 0 m (ancestor m t x) :=
  Function.iterate_succ_apply' _ _ _

theorem ancestor_add (m t k : ℕ) (x : Site) :
    ancestor m (t+k) x = ancestor m t (ancestor m k x) :=
  Function.iterate_add_apply _ _ _ _

theorem digit_mem (m t : ℕ) (x : Site) : digit m t x ∈ box m := (Tree.offset _ _).property

theorem digit_eq_sub (m t : ℕ) (x : Site) :
    digit m t x = ancestor m t x - width m • ancestor m (t+1) x := by
  rw [ancestor_succ]
  rfl

private theorem index_shift (m : ℕ) (x y : Site) :
    Block.index 0 m (x+width m • y) = Block.index 0 m x + y := by
  ext i
  have hb : (width m:ℤ) ≠ 0 := by exact_mod_cast (Block.width_pos m).ne'
  simp only [Block.index,Pi.add_apply,Pi.zero_apply,sub_zero,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply]
  rw [add_right_comm,Int.add_mul_ediv_left _ _ hb]

theorem ancestor_shift (m t : ℕ) (x y : Site) :
    ancestor m t (x+(width m)^t • y) = ancestor m t x + y := by
  induction t generalizing x y with
  | zero => simp [ancestor]
  | succ t ih =>
    rw [pow_succ,mul_smul,ancestor_succ,ih,index_shift,ancestor_succ]

theorem digit_shift {m n t : ℕ} (ht : t < n) (x y : Site) :
    digit m t (x+(width m)^n • y) = digit m t x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ n by omega)
  rw [hk,pow_add,mul_smul,digit_eq_sub,digit_eq_sub,ancestor_shift]
  rw [show (width m)^(t+1) = (width m)^t*width m by rw [pow_succ],mul_smul,ancestor_shift,
    smul_add]
  abel

theorem digit_zero (m t : ℕ) : digit m t 0 = 0 := by
  have hindex : Block.index 0 m 0 = 0 := by
    apply Block.mem_tile.mp
    rw [Block.tile,Block.center,smul_zero,add_zero]
    rw [Block.mem_move_box,sub_zero,norm_zero]
    positivity
  have ha (k : ℕ) : ancestor m k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ancestor_succ,ih,hindex]
  rw [digit_eq_sub,ha,ha,smul_zero,sub_zero]

theorem residue_succ (m t : ℕ) (x : Site) :
    residue m (t+1) x = residue m t x + (width m)^t • digit m t x := by
  simp only [residue,digit_eq_sub,smul_sub,pow_succ,mul_smul]
  abel

theorem width_radius (m t : ℕ) : width (radius m t) = (width m)^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he (a b : ℕ) : width (a+b*m) = width a + 2*b*m := by
      unfold width
      ring
    rw [radius,he,ih,pow_succ]
    unfold width
    ring

theorem radius_extent (m t : ℕ) : radius m (t+1) = Tree.extent m t := by
  have h := (width_radius m (t+1)).trans (Tree.width_extent m t).symm
  unfold width at h
  omega

private theorem box_add_nsmul {a b : ℕ} (k : ℕ) {x y : Site}
    (hx : x ∈ box a) (hy : y ∈ box b) : x+k • y ∈ box (a+k*b) := by
  rw [PhaseDiagram.Pressure.box_mem_iff] at hx hy ⊢
  intro i
  simp only [Pi.add_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Int.natCast_add,Int.natCast_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_left (hy i).1 (show (0:ℤ) ≤ k by positivity)
    linarith only [(hx i).1,h]
  · have h := mul_le_mul_of_nonneg_left (hy i).2 (show (0:ℤ) ≤ k by positivity)
    linarith only [(hx i).2,h]

theorem residue_mem (m t : ℕ) (x : Site) : residue m t x ∈ box (radius m t) := by
  induction t with
  | zero =>
    simp only [residue,ancestor_zero,radius,pow_zero,one_nsmul,sub_self]
    rw [PhaseDiagram.Pressure.box_mem_iff]
    intro i
    simp
  | succ t ih =>
    rw [residue_succ,radius]
    exact box_add_nsmul _ ih (digit_mem m t x)

theorem residue_digit {m n t : ℕ} (ht : t < n) (x : Site) :
    digit m t (residue m n x) = digit m t x := by
  simpa only [residue,smul_neg,sub_eq_add_neg] using digit_shift ht x (-ancestor m n x)

theorem ancestor_index (m n : ℕ) (x : Site) :
    ancestor m n x = Block.index 0 (radius m n) x := by
  symm
  apply Block.mem_tile.mp
  rw [Block.tile,Block.center,zero_add,Block.mem_move_box,← mem_box_norm,width_radius]
  exact residue_mem m n x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
