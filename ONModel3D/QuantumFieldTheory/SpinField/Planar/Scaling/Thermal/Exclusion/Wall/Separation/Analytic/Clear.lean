module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Exterior

/-! A surplus in the separation inequalities leaves room for all
the intermediate coordinate steps of a lattice displacement. The
test sites are measured from the original centers throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Stress.Fixed.Gap.Compact (ApartAt)

variable {m n : ℕ} {r : ℝ} {H : Stress.Fixed.Observable} {x z : Fin m → Site}

structure Clear (n : ℕ) (r : ℝ) (H : Stress.Fixed.Observable) (x : Fin m → Site) : Prop where
  far : Pairwise fun i j => 24*(r*n) < dist (x i) (x j)
  away : ∀ j, DependsOn H {u | 3*(r*n) ≤ dist u (x j)}

theorem Clear.move (h : Clear n r H x) (hr : 0 < r) (hn : 0 < n)
    (hz : ∀ k, dist (z k) (x k) ≤ r*n) :
    ApartAt z (fun _ => ⌊r*n⌋₊) ∧ Exterior H z (fun _ => ⌊r*n⌋₊) := by
  have hp : 0 < r*n := by positivity
  have hq := Nat.floor_le hp.le
  constructor
  · intro i j hij
    have hi := hz i
    rw [dist_comm] at hi
    linarith only [hi,hz j,h.far hij,hq,hp,dist_triangle (x i) (z i) (x j),
      dist_triangle (z i) (z j) (x j)]
  intro k
  refine (h.away k).mono ?_
  intro u hu hv
  have he := Critical.mem_box_norm.mp
    (Critical.Cut.box_subset (Nat.sub_le _ 1) hv)
  rw [← dist_eq_norm] at he
  change 3*(r*n) ≤ dist u (x k) at hu
  linarith only [hu,hz k,he,hq,hp,dist_triangle u (z k) (x k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
