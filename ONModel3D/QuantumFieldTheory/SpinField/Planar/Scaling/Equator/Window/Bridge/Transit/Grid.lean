module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The enlarged cubes stay inside the belt. Their overlap is
bounded independently of its size and of the spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open StatisticalMechanics Finset
open Ramp (Gap ball)
open Ramp.Budget.Geometry (cell corner belt core cell_cover)
open Record.Contact (around around_mem around_card)

variable {c x y z : Site} {R s L i : ℕ} {D : Finset Site}

def region (L s : ℕ) (z : Site) := around (corner s z) (L*s)

def multiplicity (L : ℕ) : ℝ := (2*((L:ℝ)+1)+1)^3

theorem multiplicity_pos (L : ℕ) : 0 < multiplicity L := by
  unfold multiplicity
  positivity

theorem corner_le (hs : 1 ≤ s) (h : dist (corner s y) (corner s z) ≤ ((L:ℝ)+1)*s) :
    dist y z ≤ (L:ℝ)+1 := by
  rw [dist_pi_le_iff (by positivity)] at h ⊢
  intro i
  have hi := h i
  simp only [Int.dist_eq,corner,← sub_mul,abs_mul,Int.cast_mul,
    Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s)] at hi
  rw [Int.dist_eq]
  exact le_of_mul_le_mul_right hi (by positivity : 0 < (s:ℝ))

theorem region_overlap (S : Finset Site) (hs : 1 ≤ s) (x : Site) :
    ((S.filter fun z => x ∈ region L s z).card : ℝ) ≤ multiplicity L := by
  have h : S.filter (fun z => x ∈ region L s z) ⊆ around (cell s x) (L+1) := by
    intro z hz
    have hy := around_mem.mp (mem_filter.mp hz).2
    rw [around_mem,← dist_eq_norm,Nat.cast_add,Nat.cast_one]
    rw [← dist_eq_norm,dist_comm,Nat.cast_mul] at hy
    apply corner_le hs
    rw [add_mul,one_mul]
    exact (dist_triangle _ x _).trans (add_le_add hy (in_cube.mp (cell_cover hs _)))
  refine (Nat.cast_le.mpr (card_le_card h)).trans_eq ?_
  rw [around_card,PhaseDiagram.Pressure.box_card,multiplicity]
  push_cast
  rfl

theorem sweep_sub (g : Gap c R D) : sweep g ⊆ belt g :=
  sdiff_subset_sdiff (Ramp.ball_mono (by linarith only [g.width_pos]))
    (Ramp.ball_mono (by linarith only [g.width_pos]))

theorem centers_card (g : Gap c R D) (hi : 2^i ≤ R) :
    ((centers g (2^i)).card:ℝ) ≤ 343 * ((R:ℝ)/2^i)^3 :=
  Mesh.cell_count (J := ∅) (w := 0) g
    (fun x hx => mem_filter.mpr ⟨sweep_sub g hx,by simp⟩) hi

theorem inside (g : Gap c R D) (hs : 1 ≤ s) (hr : 16*((L:ℝ)+1)*s ≤ g.width*R)
    (hz : z ∈ centers g s) : region L s z ⊆ belt g := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  intro y hy
  have he : dist y x ≤ ((L:ℝ)+1)*s := by
    rw [add_mul,one_mul]
    have ht := in_cube.mp (cell_cover hs x)
    rw [dist_comm] at ht
    rw [region,around_mem,← dist_eq_norm,Nat.cast_mul] at hy
    exact (dist_triangle _ _ _).trans (add_le_add hy ht)
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hx
  rw [in_ball (by unfold Gap.width; linarith only [g.one,g.lt] :
    0 ≤ g.b-3*g.width/8)] at hu
  rw [in_ball (by linarith only [g.one,g.width_pos] : 0 ≤ g.a+3*g.width/8)] at hl
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · rw [in_ball (by unfold Gap.width; linarith only [g.one,g.lt] :
      0 ≤ g.b-g.width/4)]
    linarith only [hu,he,hr,dist_triangle y x c,dist_nonneg (x := y) (y := x)]
  rw [in_ball (by linarith only [g.one,g.width_pos] : 0 ≤ g.a+g.width/4)]
  rw [dist_comm] at he
  linarith only [hl,he,hr,dist_triangle x y c,dist_nonneg (x := x) (y := y)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
