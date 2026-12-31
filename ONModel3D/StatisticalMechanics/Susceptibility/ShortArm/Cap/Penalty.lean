module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Budget
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Volume
import Mathlib.Tactic

/-! The wall action has a loss proportional to the sum of the squared
distances to the pole. A single violation costs at least n^120/2, while
a spin in the narrow cap costs at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap

open ExternalField (Profile unit)
open LeeYang (bias)

variable {N : ℕ+} {n r : ℕ} {j : Fin N}

def peak (n r : ℕ) := ((Wire.face r).card : ℝ) * (n:ℝ)^200

private def loss (j : Fin N) (n : ℕ) (s : Spin N) :=
  (n:ℝ)^200 * ‖s.val - (unit j).val‖^2 / 2

private theorem loss_eq (j : Fin N) (n : ℕ) (s : Spin N) :
    loss j n s = (n:ℝ)^200 - (n:ℝ)^200 * s.val j := by
  rw [loss, norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  have he : inner ℝ s.val (unit j).val = s.val j := by
    simp [unit, EuclideanSpace.inner_single_right]
  rw [he]
  ring

private theorem narrow_cost (hn : 0 < n) {σ : Pattern N (box r)} (hs : σ ∈ narrow j n r) :
    (∑ i ∈ Wire.face r, loss j n (σ i)) ≤ (box r).card := by
  have h (i : ↥(box r)) : loss j n (σ i) ≤ 1 := by
    have hu : ‖(σ i).val - (unit j).val‖ ≤ 1/(n:ℝ)^100 := hs i (Set.mem_univ i)
    unfold loss
    calc
      _ ≤ (n:ℝ)^200 * (1/(n:ℝ)^100)^2 / 2 := by gcongr
      _ = (1:ℝ)/2 := by field_simp
      _ ≤ 1 := by norm_num
  refine (Finset.sum_le_sum (s := Wire.face r) fun i _ => h i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  have ht := Finset.card_le_univ (Wire.face r)
  rw [Fintype.card_coe] at ht
  exact Nat.cast_le.mpr ht

private theorem bad_cost (hn : 0 < n) {σ : Pattern N (box r)} (hs : σ ∉ Clamp.good j n r) :
    (n:ℝ)^120/2 ≤ ∑ i ∈ Wire.face r, loss j n (σ i) := by
  change ¬∀ i ∈ Wire.face r, ‖(σ i).val - (unit j).val‖ ≤ 1/(n:ℝ)^40 at hs
  push Not at hs
  obtain ⟨i, hi, hu⟩ := hs
  have hl (k : ↥(box r)) : 0 ≤ loss j n (σ k) := by unfold loss; positivity
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => loss j n (σ k)) (fun k _ => hl k) hi)
  unfold loss
  calc
    _ = (n:ℝ)^200 * (1/(n:ℝ)^40)^2 / 2 := by field_simp
    _ ≤ _ := by gcongr

variable {K : Type} [Fintype K] {β h : ℝ} {w : Profile N} {J : K → ↥(box r) → ℝ}

private theorem action_eq (β : ℝ) (a j : Fin N) (n : ℕ) (w : Profile N)
    (J : K → ↥(box r) → ℝ) (σ : Pattern N (box r)) :
    Clamp.action β a j n r w J σ =
      Wire.action β a (box r) w J σ + peak n r - ∑ i ∈ Wire.face r, loss j n (σ i) := by
  simp only [Clamp.action, Wall.add, bias, loss_eq, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, peak]
  ring

theorem action_lower (hβ : 0 < β) (hw : Clamp.Data β j h r w J) (a : Fin N)
    (hn : 0 < n) {σ : Pattern N (box r)} (hs : σ ∈ narrow j n r) :
    peak n r - (box r).card * (budget N β h + 1) ≤ Clamp.action β a j n r w J σ := by
  rw [action_eq]
  linarith only [(abs_le.mp (action_bound hβ hw a σ)).1, narrow_cost hn hs]

theorem action_upper (hβ : 0 < β) (hw : Clamp.Data β j h r w J) (a : Fin N)
    (hn : 0 < n) {σ : Pattern N (box r)} (hs : σ ∉ Clamp.good j n r) :
    Clamp.action β a j n r w J σ ≤ peak n r + (box r).card * budget N β h - (n:ℝ)^120/2 := by
  rw [action_eq]
  linarith only [(abs_le.mp (action_bound hβ hw a σ)).2, bad_cost hn hs]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap
end
