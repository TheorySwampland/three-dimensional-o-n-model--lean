module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Thinning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Total
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Joint survival uses independence only for distinct blocks.
The expected restoration fee sums over the actual survivor sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale StatisticalMechanics

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site} {i j : ℕ}

theorem joint_survival (S : Finset ↥(t.B U)) (n : ↥(t.B U) → ℕ)
    (hn : ∀ b ∈ S, n b ≤ t.f) :
    (t.exits U).real {z | ∀ b ∈ S, n b ≤ (z b).val} = ∏ b ∈ S, t.survival (n b) := by
  let F (b : ↥(t.B U)) := {i : t.StopIndex | n b ≤ i.val}
  change (t.exits U).real ((S : Set ↥(t.B U)).pi F) = _
  rw [Measure.real,exits,Measure.pi_pi_finset,ENNReal.toReal_prod]
  exact prod_congr rfl fun b hb => t.firstExit_tail (hn b hb)

theorem alive_probability (hi : i ≤ t.f) (b : ↥(t.B U)) :
    (t.exits U).real {z | b ∈ t.alive i z} = t.survival i := by
  simpa [t.mem_alive] using t.joint_survival {b} (fun _ => i) (fun _ _ => hi)

theorem pair_probability (hi : i ≤ t.f) (hj : j ≤ t.f) {a b : ↥(t.B U)} (hne : a ≠ b) :
    (t.exits U).real {z | a ∈ t.alive i z ∧ b ∈ t.alive j z} = t.survival i * t.survival j := by
  have ht := t.joint_survival {a,b} (fun x => if x = a then i else j)
    (fun x _ => by split <;> assumption)
  simpa [t.mem_alive,hne,hne.symm] using ht

theorem alive_mean (hi : i ≤ t.f) (U : Finset Site) :
    (∫ z, ((t.alive i z).card:ℝ) ∂t.exits U) = (t.B U).card * t.survival i := by
  let F (b : ↥(t.B U)) := {z : t.Stops U | b ∈ t.alive i z}
  have he : (fun z : t.Stops U => ((t.alive i z).card:ℝ)) =
      fun z => ∑ b, (F b).indicator 1 z := by
    funext z
    simp only [F,Set.indicator,Set.mem_ofPred_eq,t.mem_alive,Pi.one_apply,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have h (b : ↥(t.B U)) :
      (∫ z, (F b).indicator 1 z ∂t.exits U) = t.survival i :=
    (integral_indicator_one (Set.to_countable (F b)).measurableSet).trans (t.alive_probability hi b)
  simp only [h,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

variable {c : Site}

theorem terminal_probability (hu : U ⊆ move c (box (2*R))) :
    (t.exits U).real {z | (t.alive t.f z).Nonempty} ≤ 343 * N^(-epsilon t.α) := by
  rw [show {z : t.Stops U | (t.alive t.f z).Nonempty} =
    ⋃ b, {z | b ∈ t.alive t.f z} by ext; simp [Finset.Nonempty]]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp only [t.alive_probability le_rfl,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact t.terminal_price hu

theorem restoration_mean (hu : U ⊆ move c (box (2*R))) {K : ℝ} (hk : 1 ≤ K)
    (hr : K * N^t.σ ≤ t.r) :
    (∫ z, ∑ i ∈ range t.f, ((t.alive i z).card:ℝ) *
      whiteCost ν R t.r N t.α (step t.J) K (t.height i) ∂t.exits U) ≤
      343 * (t.J * allowance t.α t.C K N) := by
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine le_trans ?_ (t.restore_price hu hk hr)
  apply sum_le_sum
  intro i hi
  rw [integral_mul_const,t.alive_mean (mem_range.mp hi).le]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
