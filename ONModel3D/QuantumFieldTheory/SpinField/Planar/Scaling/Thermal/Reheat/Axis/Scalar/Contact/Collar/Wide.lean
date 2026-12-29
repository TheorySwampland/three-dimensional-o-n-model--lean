module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Collar
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Tactic.Ring

/-! Two eightfold steps extend the magnetic comparison to the larger
collar containing the full cutoff shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

def Collar64 (b : Length.Band) (k : ℕ) (y v : Site) (K : ℝ) : Prop :=
  let U := move 0 (box k)
  let A := move 0 (box (64 * k))
  neighborhood U ⊆ A ∧ y ∉ U ∧ v ∉ U ∧ (8 : ℝ) * k * m b ≤ 1 ∧
    (8 : ℝ) * (64 * k) * m b ≤ 1 ∧
    leg (XY.freeState b) k ≤ K * leg (XY.freeState b) (64 * k)

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing}
  {b : ℕ → Length.Band} {r : ℝ} {y v : ℕ → Site}

theorem collar64 (h : Realization S b a z P) (hr : 0 < r)
    (hy : Tendsto (fun i => Stress.position (a i) (y i)) atTop (𝓝 (axisPoint r)))
    (hv : Tendsto (fun i => Stress.position (a i) (v i)) atTop (𝓝 (axisPoint 1)))
    {k : ℕ → ℕ} (hk : Tendsto (fun i => (a i).val * k i) atTop (𝓝 0))
    (hpos : ∀ᶠ i in atTop, 1 ≤ k i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in atTop, Collar64 (b i) (k i) (y i) (v i) K := by
  have hk8 : Tendsto (fun i => (a i).val * (↑(8 * k i : ℕ) : ℝ)) atTop (𝓝 0) := by
    have ht := hk.const_mul (8 : ℝ)
    rw [mul_zero] at ht
    refine ht.congr fun i => ?_
    push_cast
    ring
  have hp8 : ∀ᶠ i in atTop, 1 ≤ 8 * k i :=
    hpos.mono fun i hi => by omega
  have hm64 : Tendsto (fun i => (8 : ℝ) * (64 * k i) * m (b i)) atTop (𝓝 0) := by
    have ht := (hk.mul h.mass).const_mul (512 : ℝ)
    rw [mul_zero, mul_zero] at ht
    refine ht.congr fun i => ?_
    rw [mul_mul_mul_comm (a i).val, mul_inv_cancel₀ (a i).property.ne', one_mul]
    ring
  obtain ⟨K, hK, hK'⟩ := collar h hr hy hv hk hpos
  obtain ⟨L, hL, hL'⟩ := collar h hr hy hv hk8 hp8
  refine ⟨K * L, one_le_mul_of_one_le_of_one_le hK hL, ?_⟩
  filter_upwards [hK', hL', hm64.eventually_le_const zero_lt_one] with i h₀ h₁ hm
  obtain ⟨hsub, hyi, hvi, hmass, hleg⟩ := h₀
  obtain ⟨_, _, _, _, hleg'⟩ := h₁
  rw [show 8 * (8 * k i) = 64 * k i by omega] at hleg'
  have hbox : move 0 (box (8 * k i)) ⊆ move 0 (box (64 * k i)) :=
    Finset.map_subset_map.mpr (Cut.box_subset (by omega))
  refine ⟨hsub.trans hbox, hyi, hvi, hmass, hm, hleg.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hleg' (zero_le_one.trans hK)

theorem collar64_floor (h : Realization S b a z P) (hr : 0 < r)
    (hy : Tendsto (fun i => Stress.position (a i) (y i)) atTop (𝓝 (axisPoint r)))
    (hv : Tendsto (fun i => Stress.position (a i) (v i)) atTop (𝓝 (axisPoint 1)))
    {s : ℕ → ℝ} (hpos : ∀ i, 0 < s i)
    (hs : Tendsto s atTop (𝓝 0)) (ha : Tendsto (fun i => (a i).val / s i) atTop (𝓝 0)) :
    let k := fun i => innerRadius (a i) (s i)
    Tendsto (fun i => (a i).val * k i / s i) atTop (𝓝 (1 / 8)) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in atTop, Collar64 (b i) (k i) (y i) (v i) K := by
  obtain ⟨ht, hk, hki⟩ := innerRadius_limit hpos hs ha
  exact ⟨ht, collar64 h hr hy hv hk hki⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
