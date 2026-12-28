module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Ratio
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Action
import Mathlib.Tactic

/-! Pairing the two possibilities for a sign. Diagonal edges cancel under a sign change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open FixedCenter.Large.Sign (energy load toggle hidden flip_flip toggle_hidden energy_toggle)

def changeAt (i : T) : (T → ℤˣ) ≃ (T → ℤˣ) := Equiv.mulLeft (Pi.mulSingle i (-1))

omit [AddCommGroup T] [Fintype T] in
theorem change_bit (i : T) (ε : T → ℤˣ) : bit i (changeAt i ε) = -bit i ε := by
  change bit i (Pi.mulSingle i (-1) * ε) = _
  rw [bit_mul]
  simp [bit,unit]

omit [AddCommGroup T] [Fintype T] in
theorem change_val (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    val i σ (changeAt i ε) = -val i σ ε := by
  rw [val, change_bit, neg_mul, val]

omit [AddCommGroup T] [Fintype T] in
theorem change_other {i j : T} (hj : j ≠ i) (σ : T → Spin N) (ε : T → ℤˣ) :
    val j σ (changeAt i ε) = val j σ ε := by
  change val j σ (Pi.mulSingle i (-1) * ε) = _
  simp [val,bit,Pi.mulSingle_eq_of_ne hj]

omit [AddCommGroup T] in
theorem change_rest (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    rest i σ (changeAt i ε) = rest i σ ε := by
  rw [rest_eq, rest_eq]
  exact sum_congr rfl fun _ hj => change_other (ne_of_mem_erase hj) σ ε

theorem change_source (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) :
    source β p h i σ (changeAt i ε) = source β p h i σ ε := by
  rw [source, source]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp [edge]
  · rw [change_other hj]

theorem diagonal (β : ℝ) (p : Site →+ T) (x : T → ℝ) :
    energy (interaction β p) x = energy (edge β p) x +
      (∑ i, interaction β p i i * (x i)^2) / 2 := by
  rw [energy, energy, ← add_div, ← sum_add_distrib]
  refine congrArg (· / (2:ℝ)) (sum_congr rfl fun i _ => ?_)
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, edge β p i j * (x i * x j)) =
      ∑ j ∈ univ.erase i, interaction β p i j * (x i * x j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [edge, ite_eq_right (Ne.symm (ne_of_mem_erase hj))]
  rw [he]
  simp [edge,sq,add_comm]

theorem interaction_toggle (β : ℝ) (p : Site →+ T) (i : T) (σ : T → Spin N) :
    energy (interaction β p) (axis σ) - energy (interaction β p) (axis (toggle 0 i σ)) =
      2 * (axis σ i * ∑ m, edge β p i m * axis σ m) := by
  have he (j : T) : axis (toggle 0 i σ) j ^ 2 = axis σ j ^ 2 := by
    rw [axis, toggle_hidden, axis]
    split <;> simp
  rw [diagonal,diagonal]
  simp_rw [he]
  rw [add_sub_add_right_eq_sub]
  exact energy_toggle (a := 0) (edge_symm β p) (fun j => by simp [edge]) i σ

theorem change_action (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) :
    action β p h (flip 0 ε σ) - action β p h (flip 0 (changeAt i ε) σ) =
      2 * bit i ε * (axis σ i * source β p h i σ ε) := by
  have hu : flip 0 (changeAt i ε) σ = toggle 0 i (flip 0 ε σ) :=
    (flip_flip (Pi.mulSingle i (-1)) ε σ).symm
  have hv (j : T) : axis (flip 0 ε σ) j = val j σ ε :=
    FixedCenter.Large.Sign.flip_hidden _ _ _
  have hl : load (fun _ => h) (axis (flip 0 ε σ)) -
      load (fun _ => h) (axis (toggle 0 i (flip 0 ε σ))) =
      2 * h * axis (flip 0 ε σ) i := Ghost.load_toggle (a := 0) (fun _ => h) i _
  rw [action_flip, action_flip, add_sub_add_right_eq_sub, hu, add_sub_add_comm,
    interaction_toggle, hl]
  simp only [hv,source,val]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
