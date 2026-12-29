module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Family
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A vanishing inner window remains inside its eightfold collar,
with comparable magnetic legs and both axial sites outside the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

def Collar (b : Length.Band) (k : ℕ) (y v : Site) (K : ℝ) : Prop :=
  let U := move 0 (box k)
  let A := move 0 (box (8 * k))
  neighborhood U ⊆ A ∧ y ∉ U ∧ v ∉ U ∧ (8 : ℝ) * k * m b ≤ 1 ∧
    leg (XY.freeState b) k ≤ K * leg (XY.freeState b) (8 * k)

private theorem move_origin (k : ℕ) : move 0 (box k) = box k := by
  ext x
  simpa using mem_move (Λ := box k) 0 x

private theorem eventually_outside {a : ℕ → Spacing} {k : ℕ → ℕ} {y : ℕ → Site} {r : ℝ}
    (hr : 0 < r) (hk : Tendsto (fun i => (a i).val * k i) atTop (𝓝 0))
    (hy : Tendsto (fun i => Stress.position (a i) (y i)) atTop (𝓝 (axisPoint r))) :
    ∀ᶠ i in atTop, y i ∉ move 0 (box (k i)) := by
  have hn : Tendsto (fun i => ‖Stress.position (a i) (y i)‖) atTop (𝓝 r) := by
    simpa only [axisPoint, Pi.norm_single, Real.norm_of_nonneg hr.le] using hy.norm
  filter_upwards [hk.eventually_lt_const (half_pos hr),
    hn.eventually_const_lt (half_lt_self hr)] with i hi hni hmem
  have he : ‖Stress.position (a i) (y i)‖ = (a i).val * ‖y i‖ := norm_sample_site (a i) (y i)
  rw [move_origin] at hmem
  have hp := mul_le_mul_of_nonneg_left (mem_box_norm.mp hmem) (a i).property.le
  exact (not_lt_of_ge (he.trans_le hp)) (hi.trans hni)

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing}
  {b : ℕ → Length.Band} {r : ℝ} {y v : ℕ → Site}

theorem collar (h : Realization S b a z P) (hr : 0 < r)
    (hy : Tendsto (fun i => Stress.position (a i) (y i)) atTop (𝓝 (axisPoint r)))
    (hv : Tendsto (fun i => Stress.position (a i) (v i)) atTop (𝓝 (axisPoint 1)))
    {k : ℕ → ℕ} (hk : Tendsto (fun i => (a i).val * k i) atTop (𝓝 0))
    (hpos : ∀ᶠ i in atTop, 1 ≤ k i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in atTop, Collar (b i) (k i) (y i) (v i) K := by
  obtain ⟨α, C, _, _, hC, hrow⟩ :=
    Infrared.Panel.White.Power.rows_of_current Current.bounded_twist
  have hm : Tendsto (fun i => (8 : ℝ) * k i * m (b i)) atTop (𝓝 0) := by
    have ht := (hk.mul h.mass).const_mul (8 : ℝ)
    rw [mul_zero, mul_zero] at ht
    refine ht.congr fun i => ?_
    rw [mul_mul_mul_comm (a i).val, mul_inv_cancel₀ (a i).property.ne', one_mul]
    ring
  refine ⟨32 * C, by linarith, ?_⟩
  filter_upwards [hpos, hm.eventually_le_const zero_lt_one, eventually_outside hr hk hy,
    eventually_outside zero_lt_one hk hv] with i hi hmi hyi hvi
  have hm' : ((8 * k i : ℕ) : ℝ) * m (b i) ≤ 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmi
  refine ⟨?_, hyi, hvi, hmi, Infrared.Panel.White.Probe.eight_leg
    (hrow (b i) (b i).property (8 * k i) hm') hi le_rfl⟩
  rw [move_origin, move_origin]
  intro x hx
  have hle : k i + 1 ≤ 8 * k i := by omega
  exact mem_box_norm.mpr ((mem_box_norm.mp (Activation.neighborhood_box _ hx)).trans
    (Nat.cast_le.mpr hle))

/-- Inner radius whose eightfold collar has approximately the given physical size. -/
def innerRadius (a : Spacing) (s : ℝ) : ℕ := ⌊s / (8 * a.val)⌋₊

theorem innerRadius_limit {s : ℕ → ℝ} (hpos : ∀ i, 0 < s i)
    (hs : Tendsto s atTop (𝓝 0)) (ha : Tendsto (fun i => (a i).val / s i) atTop (𝓝 0)) :
    let k := fun i => innerRadius (a i) (s i)
    Tendsto (fun i => (a i).val * k i / s i) atTop (𝓝 (1 / 8)) ∧
      Tendsto (fun i => (a i).val * k i) atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 1 ≤ k i := by
  dsimp only
  have hi : Tendsto (fun i => s i / (a i).val) atTop atTop := by
    have hn : Tendsto (fun i => (a i).val / s i) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun i =>
        div_pos (a i).property (hpos i)⟩
    exact (tendsto_inv_nhdsGT_zero.comp hn).congr fun i => inv_div _ _
  have hf (i : ℕ) : (1 / 8 : ℝ) * (s i / (a i).val) = s i / (8 * (a i).val) := by
    field_simp
  have ht : Tendsto (fun i => (a i).val * innerRadius (a i) (s i) / s i)
      atTop (𝓝 (1 / 8)) := by
    refine ((tendsto_nat_floor_mul_div_atTop
      (by norm_num : 0 ≤ (1 / 8 : ℝ))).comp hi).congr fun i => ?_
    simp only [Function.comp_apply, hf, innerRadius, div_div_eq_mul_div,
      mul_comm (a i).val]
  refine ⟨ht, ?_, ?_⟩
  · have ht' := ht.mul hs
    rw [mul_zero] at ht'
    exact ht'.congr fun i => div_mul_cancel₀ _ (hpos i).ne'
  · filter_upwards [hi.eventually_ge_atTop 8] with i hi'
    apply Nat.le_floor
    rw [← hf]
    push_cast
    linarith only [hi']

theorem collar_floor (h : Realization S b a z P) (hr : 0 < r)
    (hy : Tendsto (fun i => Stress.position (a i) (y i)) atTop (𝓝 (axisPoint r)))
    (hv : Tendsto (fun i => Stress.position (a i) (v i)) atTop (𝓝 (axisPoint 1)))
    {s : ℕ → ℝ} (hpos : ∀ i, 0 < s i)
    (hs : Tendsto s atTop (𝓝 0)) (ha : Tendsto (fun i => (a i).val / s i) atTop (𝓝 0)) :
    let k := fun i => innerRadius (a i) (s i)
    Tendsto (fun i => (a i).val * k i / s i) atTop (𝓝 (1 / 8)) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in atTop, Collar (b i) (k i) (y i) (v i) K := by
  obtain ⟨ht, hk, hki⟩ := innerRadius_limit hpos hs ha
  exact ⟨ht, collar h hr hy hv hk hki⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
