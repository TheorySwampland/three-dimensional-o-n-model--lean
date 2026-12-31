module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! The leaves of an annular report have the indicated coarse
ancestor. The two balanced remainders together cost less than one
coarse step in the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Selection.Return.Local.Digit.Hole
open Erase (inputs)
open scoped Classical
variable {A : Type} [Fintype A] {m g H n : ℕ} {K : Channel (width m) A}

private theorem first_ancestor (hc : Mixing.Interior K) {x : Site} {S : Finset Site}
    (hx : x ∈ K.support S) : ancestor m 1 x ∈ S := by
  obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have he : ancestor m 1 (width m • y + z) = y := by
    change Block.index 0 m (width m • y + z) = y
    apply Block.mem_tile.mp
    rw [Block.tile,Block.center,zero_add,Block.mem_move_box,add_sub_cancel_left]
    exact mem_box_norm.mp (Terminal.cell hc ⟨z,hz⟩).property
  rwa [he]

theorem inputs_ancestor (hc : Mixing.Interior K) {x : Site} {S : Finset Site}
    (hx : x ∈ inputs K S n) : ancestor m (n+1) x ∈ S := by
  induction n generalizing x with
  | zero => exact first_ancestor hc (by simpa only [inputs] using hx)
  | succ n ih =>
    rw [inputs] at hx
    rw [ancestor_add]
    exact ih (first_ancestor hc hx)

theorem distance (m n : ℕ) (x y : Site) :
    ‖x-y‖ ≤ (width m:ℝ)^n * (‖ancestor m n x - ancestor m n y‖+1) := by
  let z := ancestor m n x - ancestor m n y
  have hr (u : Site) : ‖residue m n u‖ ≤ (radius m n:ℝ) := mem_box_norm.mp (residue_mem m n u)
  have hh : (width m:ℝ)^n = 2 * (radius m n:ℝ) + 1 := by
    rw [← Nat.cast_pow,← width_radius]
    simp [width]
  have he : x-y = residue m n x - residue m n y + (width m)^n • z := by
    dsimp only [residue,z]
    rw [smul_sub]
    abel
  rw [he,mul_add,mul_one]
  refine (norm_add_le ..).trans (le_trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (hr x) (hr y))) (norm_nsmul_le ..)) ?_)
  rw [Nat.cast_pow]
  dsimp only [z]
  linarith only [hh]

theorem input_distance (hc : Mixing.Interior K) (hg : 0 < g) (hH : 0 < H)
    {a : Signal.Mark} (hd : width m * (g*H) ≤ a.2.1)
    {x : Site} (hx : x ∈ inputs K (shell m g H a).2 (shell m g H a).1)
    (hb : 1 < width m) :
    (g:ℝ) * ‖x-a.1‖ ≤ 2 * a.2.1 := by
  let t := stop m g H a.2.1 + 1
  have he := inputs_ancestor hc hx
  have hr : ‖ancestor m t x - ancestor m t a.1‖ ≤ (H:ℝ) :=
    mem_box_norm.mp ((ring_mem (ancestor m t a.1) _ H).mp he).1
  have hs : (width m:ℝ)^t * ((g:ℝ)*H) ≤ a.2.1 := by exact_mod_cast (dimensions hb hg hH hd).1
  have h₁ : (1:ℝ) ≤ H := by exact_mod_cast hH
  calc
    _ ≤ g * ((width m:ℝ)^t * (H+1:ℝ)) :=
      mul_le_mul_of_nonneg_left ((distance m t x a.1).trans
        (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (by positivity))) (by positivity)
    _ ≤ g * ((width m:ℝ)^t * (H+(H:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl h₁) (by positivity)) (by positivity)
    _ = 2*((width m:ℝ)^t * ((g:ℝ)*H)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
