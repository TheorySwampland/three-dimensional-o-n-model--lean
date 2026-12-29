module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed physical radius gives disjoint mesoscopic windows at both
axial separations, with one common bound on their magnetic unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Drop (axial)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

private theorem disjoint_window (s : Spacing) (d : ℕ) (x : Site)
    (hx : 2 * (s.val * d) + s.val < ‖Stress.position s x‖) :
    Disjoint (move x (box d)) (neighborhood (move 0 (box d))) := by
  have hzero : move 0 (box d) = box d := by
    ext u
    simpa using mem_move (Λ := box d) 0 u
  rw [hzero]
  refine Finset.disjoint_left.mpr fun w hw hn => ?_
  obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hw
  change x + u = w at he
  have hsub : x = w - u := by rw [← he, add_sub_cancel_right]
  have hle : ‖x‖ ≤ (d : ℝ) + 1 + d := calc
    ‖x‖ ≤ ‖w‖ + ‖u‖ := hsub ▸ norm_sub_le w u
    _ ≤ (d : ℝ) + 1 + d := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        add_le_add (mem_box_norm.mp (Activation.neighborhood_box d hn)) (mem_box_norm.mp hu)
  have hp : ‖Stress.position s x‖ = s.val * ‖x‖ := norm_sample_site s x
  rw [hp] at hx
  have h := mul_le_mul_of_nonneg_left hle s.property.le
  linarith only [hx, h]

private theorem eventually_disjoint_window {a : ℕ → Spacing} {d : ℕ → ℕ}
    {y : ℕ → Site} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 4 * ρ < t) (ha : Vanishing a)
    (hd : Tendsto (fun i => (a i).val * d i) atTop (𝓝 ρ))
    (hy : Tendsto (fun i => Stress.position (a i) (y i)) atTop (𝓝 (axisPoint t))) :
    ∀ᶠ i in atTop, Disjoint (move (y i) (box (d i))) (neighborhood (move 0 (box (d i)))) := by
  have hn : Tendsto (fun i => ‖Stress.position (a i) (y i)‖) atTop (𝓝 t) := by
    simpa only [axisPoint, Pi.norm_single, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
      using hy.norm
  have hs : Tendsto (fun i => 2 * ((a i).val * d i) + (a i).val) atTop (𝓝 (2 * ρ)) := by
    simpa only [add_zero] using (hd.const_mul 2).add ha
  filter_upwards [hs.eventually_lt_const (show 2 * ρ < 4 * ρ by linarith),
    hn.eventually_const_lt ht] with i hi hyi
  exact disjoint_window (a i) (d i) (y i) (hi.trans hyi)

/-- A common outer lattice radius for the two separated axial configurations. -/
theorem distance {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing}
    {b : ℕ → Length.Band} (h : Realization S b a z P) (hS : IsRawField S)
    {r : ℝ} (hr : 0 < r) {y v : ℕ → Site}
    (hy : Tendsto (fun i => Stress.position (a i) (y i)) atTop (𝓝 (axisPoint r)))
    (hv : Tendsto (fun i => Stress.position (a i) (v i)) atTop (𝓝 (axisPoint 1)))
    {l : ℕ → ℕ} (hl : Tendsto (fun i => (a i).val * l i) atTop (𝓝 0)) :
    ∃ (d : ℕ → ℕ) (B : ℝ), 1 ≤ B ∧
      Tendsto (fun i => (l i : ℝ) / d i) atTop (𝓝 0) ∧
      ∀ L : ℕ, ∀ᶠ i in atTop, 1 ≤ d i ∧ L * l i ≤ d i ∧
        (8 : ℝ) * d i * m (b i) ≤ 1 ∧ (z i).val * leg (XY.freeState (b i)) (d i) ≤ B ∧
        Disjoint (move (y i) (box (d i))) (neighborhood (move 0 (box (d i)))) ∧
        Disjoint (move (v i) (box (d i))) (neighborhood (move 0 (box (d i)))) := by
  let ρ : ℝ := min r 1 / 8
  have hρ : 0 < ρ := div_pos (lt_min hr zero_lt_one) (by norm_num)
  have hyr : 4 * ρ < r := by
    have hh : min r 1 ≤ r := min_le_left _ _
    dsimp only [ρ]
    linarith
  have hv1 : 4 * ρ < 1 := by
    have hh : min r 1 ≤ 1 := min_le_right _ _
    dsimp only [ρ]
    linarith
  let d (i : ℕ) := Reheat.distance (a i) ρ
  have hd : Tendsto (fun i => (a i).val * d i) atTop (𝓝 ρ) := distance_limit h.fine hρ
  have hratio : Tendsto (fun i => (l i : ℝ) / d i) atTop (𝓝 0) := by
    rw [← zero_div ρ]
    exact (hl.div hd hρ.ne').congr fun i => mul_div_mul_left _ _ (a i).property.ne'
  have hm : Tendsto (fun i => (8 : ℝ) * d i * m (b i)) atTop (𝓝 0) := by
    have ht := (hd.mul h.mass).const_mul (8 : ℝ)
    rw [mul_zero, mul_zero] at ht
    refine ht.congr fun i => ?_
    rw [mul_mul_mul_comm (a i).val, mul_inv_cancel₀ (a i).property.ne', one_mul]
    ring
  have hleg : Tendsto (fun i => (z i).val * leg (XY.freeState (b i)) (d i))
      atTop (𝓝 (Real.sqrt (profile P ρ))) := by
    refine (h.axis_all hS hρ).sqrt.congr fun i => ?_
    change Real.sqrt ((z i).val ^ 2 * axial (XY.freeState (b i)) (d i)) = _
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (z i).property.le]
    rfl
  let B : ℝ := max 1 (Real.sqrt (profile P ρ) + 1)
  have hB : Real.sqrt (profile P ρ) < B :=
    (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨d, B, le_max_left _ _, hratio, fun L => ?_⟩
  have hL : Tendsto (fun i => (L : ℝ) * ((l i : ℝ) / d i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hratio.const_mul (L : ℝ)
  filter_upwards [(distance_top h.fine hρ).eventually_ge_atTop 1,
    hL.eventually_le_const zero_lt_one, hm.eventually_le_const zero_lt_one,
    hleg.eventually_le_const hB, eventually_disjoint_window hρ hyr h.fine hd hy,
    eventually_disjoint_window hρ hv1 h.fine hd hv] with i hdi hLi hmi hBi hyi hvi
  have hdi' : (0 : ℝ) < d i := Nat.cast_pos.mpr hdi
  rw [← mul_div_assoc, div_le_iff₀ hdi', one_mul] at hLi
  exact ⟨hdi, by exact_mod_cast hLi, hmi, hBi, hyi, hvi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
