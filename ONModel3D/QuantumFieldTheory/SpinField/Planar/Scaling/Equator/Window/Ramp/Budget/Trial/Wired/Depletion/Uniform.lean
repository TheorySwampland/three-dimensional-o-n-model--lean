module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Zero
import Mathlib.Tactic.Positivity

/-! One common row estimate for every depleted table on every
remote patch, including zero radius at the contracted site. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
local notation "G" => freeGraph betaChi_pos.le (box N)
local notation "G₁" => identify G (oneRoot A)
local notation "S" => Finset.image some (Weak.left s N)

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
variable {q : Option ↥(box N) → ℝ}
local notation "D₁" => environment G₁ q

open NonGaussian.Bridge (response_nonneg)
open Filter

def Rows (K : ℝ) (s N : ℕ) : Prop :=
  ∀ {d : ℕ} {A : Finset ↥(box N)} {c : Site} {q : Option ↥(box N) → ℝ},
    Far s d A c → Ready s q →
    let g := environment (identify (freeGraph betaChi_pos.le (box N)) (oneRoot A)) q
    fixed g none (Finset.image some (Weak.left s N)) * Wire.weight betaChi s ≤
      K * ∑ y ∈ box (3*s), response g 1 none (sample N y)

theorem row_estimate (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, ∀ᶠ N : ℕ in atTop, Rows K s N := by
  obtain ⟨H,hH,hc⟩ := cap ht
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Remote.peaks ht
  obtain ⟨n,hn⟩ := exists_nat_gt (H^2 * slidingConstant)
  let L := max (4*l) n
  have hL : 4*l ≤ L := le_max_left _ _
  have h₀ := Weak.bound_pos H K M L
  refine ⟨Weak.bound H K M L,h₀,fun s => ?_⟩
  have hb : betaChi ∈ Set.Icc (betaChi/2) betaChi := ⟨half_le_self betaChi_pos.le,le_rfl⟩
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ≤ s, Peak betaChi i → M < quotient betaChi (2^i) →
      Remote.Uniform betaChi_pos.le K N l (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic s)).mpr fun i _ => ?_
    by_cases hi : Peak betaChi i ∧ M < quotient betaChi (2^i)
    · exact (hp ⟨betaChi,hb⟩ i hi.1 hi.2).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ h h' => (hi ⟨h,h'⟩).elim
  filter_upwards [he] with N hn'
  intro d A c q h r₀ g
  rcases (r₀.nonneg none).eq_or_lt with hz|hz
  · rw [fixed_zero _ hz.symm (by simp),zero_mul]
    exact mul_nonneg h₀.le (sum_nonneg fun _ _ => response_nonneg ..)
  exact (local_step (q := q) h).select (local_arm h r₀ (hc N))
    ((on_peak h r₀ hz hn' (by omega)).weaken hL)
    ⟨betaChi_pos,le_rfl⟩ (zero_lt_one.trans_le hH) hK.le hM (by omega)
    (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _))) le_rfl h.recover

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
