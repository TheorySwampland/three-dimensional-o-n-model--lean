module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Translate
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Reading
import Mathlib.Tactic.Abel

/-! The weight of a site moves with the environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Color
open Directional (adjacent)
open Mark (Axes)
open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span (ray conduct fan sphere hub shell near cost)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ}

/-- The translate of a bond. -/
def moveBond (c : Site) : LatticeBond ≃ LatticeBond := (Equiv.addLeft c).prodCongr (Equiv.refl _)

theorem target_moveBond (c : Site) (e : LatticeBond) : target (moveBond c e) = c + target e :=
  add_assoc c e.1 _

theorem bondsIn_move (c : Site) (Q : Finset Site) :
    bondsIn (move c Q) = (bondsIn Q).map (moveBond c).toEmbedding := by
  ext e
  obtain ⟨f, rfl⟩ := (moveBond c).surjective e
  rw [show moveBond c f = (moveBond c).toEmbedding f from rfl, Finset.mem_map', mem_bondsIn, mem_bondsIn]
  change c + f.1 ∈ _ ∧ target (moveBond c f) ∈ _ ↔ _
  rw [target_moveBond, mem_move, mem_move]

theorem sum_bondsIn_move (c : Site) (Q : Finset Site) (f : LatticeBond → ℝ) :
    ∑ e ∈ bondsIn (move c Q), f e = ∑ e ∈ bondsIn Q, f (moveBond c e) := by
  rw [bondsIn_move, Finset.sum_map]
  rfl

theorem move_add (c i : Site) (Q : Finset Site) : move (c + i) Q = move c (move i Q) := by
  simp only [move, Finset.map_map]
  congr 1
  ext y : 1
  exact add_assoc c i y

theorem ray_shift (β : ℝ) (x y : Site → ℝ) (n : ℕ) (c u : Site) (d : Fin 3 × Bool) :
    ray β x y n (c + u) d = ray β (fun z => x (c + z)) (fun z => y (c + z)) n u d := by
  simp only [ray, conduct, add_assoc]

theorem fan_shift (β : ℝ) (x y : Site → ℝ) (n : ℕ) (c u : Site) :
    fan β x y n (c + u) = fan β (fun z => x (c + z)) (fun z => y (c + z)) n u := by
  simp only [fan, ray_shift]

theorem sphere_shift (c i : Site) (l : ℕ) : sphere (c + i) l = move c (sphere i l) := by
  ext z
  obtain ⟨w, rfl⟩ : ∃ w, z = c + w := ⟨z - c, by abel⟩
  rw [mem_move, sphere, sphere, Finset.mem_filter, Finset.mem_filter, move_add, mem_move]
  simp only [Pi.add_apply, add_sub_add_left_eq_sub]

theorem weight_shift (β : ℝ) (x y : Site → ℝ) (n : ℕ) (c i : Site) :
    Span.weight β x y n (c + i) = Span.weight β (fun z => x (c + z)) (fun z => y (c + z)) n i := by
  have h1 : hub β x y n (c + i) = hub β (fun z => x (c + z)) (fun z => y (c + z)) n i := by
    simp only [hub, shell, sphere_shift, sum_bondsIn_move, target_moveBond]
    rfl
  have h2 : ∑ e ∈ near (c + i), (fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e))⁻¹ =
      ∑ e ∈ near i, (fan β (fun z => x (c + z)) (fun z => y (c + z)) (3 * n) e.1 +
        fan β (fun z => x (c + z)) (fun z => y (c + z)) (3 * n) (target e))⁻¹ := by
    rw [near, near, move_add, sum_bondsIn_move]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [target_moveBond, ← fan_shift, ← fan_shift]
    rfl
  have h3 (f : Site → ℝ) : ∑ z ∈ adjacent (c + i), f z = ∑ z ∈ adjacent i, f (c + z) := by
    rw [adjacent_shift, move, Finset.sum_map]
    rfl
  rw [Span.weight, Span.weight, h1, h2, h3, h3]

/-- The weight in a translated environment. -/
theorem cost_shift (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c i : Site) (η : SpinConfiguration N) :
    cost β E n i (shift c η) = cost β E n (c + i) η := by
  rw [cost, cost, weight_shift]
  simp only [← Retain.height_shift hβ]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
