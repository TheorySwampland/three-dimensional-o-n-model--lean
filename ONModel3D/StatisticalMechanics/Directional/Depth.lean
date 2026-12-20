module

public import ONModel3D.StatisticalMechanics.Directional.Distance
import Mathlib.Order.Lattice.Nat

/-! Lattice distance to the complement of a finite region,
ising-ii/random.md, lines 11–34 and 110–112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter

def depth (B : Finset Site) (x : Site) : ℕ := sInf (steps x '' (B : Set Site)ᶜ)

theorem depth_le {B : Finset Site} (x : Site) {y : Site} (hy : y ∉ B) :
    depth B x ≤ steps x y :=
  Nat.sInf_le ⟨y, hy, rfl⟩

theorem exists_depth (B : Finset Site) (x : Site) : ∃ y ∉ B, steps x y = depth B x := by
  obtain ⟨z, hz⟩ := B.exists_notMem
  exact Nat.sInf_mem (s := steps x '' (B : Set Site)ᶜ) ⟨_, z, hz, rfl⟩

theorem depth_ge {B : Finset Site} {x : Site} {d : ℕ} (h : ∀ y ∉ B, d ≤ steps x y) :
    d ≤ depth B x := by
  obtain ⟨y, hy, he⟩ := exists_depth B x
  exact (h y hy).trans_eq he

theorem depth_triangle (B : Finset Site) (x y : Site) :
    depth B x ≤ steps x y + depth B y := by
  obtain ⟨z, hz, he⟩ := exists_depth B y
  rw [← he]
  exact (depth_le x hz).trans (steps_triangle x y z)

theorem coord_le_steps (x y : Site) (i : Fin 3) : (x i - y i).natAbs ≤ steps x y :=
  Finset.single_le_sum (f := fun j => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem depth_pos {B : Finset Site} {x : Site} (hx : x ∈ B) : 0 < depth B x := by
  refine depth_ge (d := 1) fun y hy => ?_
  by_contra hn
  have he : x = y := by
    funext i
    have := coord_le_steps x y i
    omega
  exact hy (he ▸ hx)

theorem depth_box (x : Site) : Tendsto (fun L => depth (box L) x) atTop atTop := by
  refine tendsto_atTop.mpr fun d => ?_
  filter_upwards [eventually_ge_atTop (steps 0 x + d)] with L hL
  refine depth_ge fun y hy => ?_
  by_contra hn
  apply hy
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hc := (coord_le_steps 0 y i).trans (steps_triangle 0 x y)
  rw [Pi.zero_apply] at hc
  omega

end QFTModel.ONModel3D.StatisticalMechanics.Directional
