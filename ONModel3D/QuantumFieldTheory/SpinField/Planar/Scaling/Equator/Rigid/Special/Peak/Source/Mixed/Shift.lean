module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Positivity

/-! A short transverse displacement still admits a fixed physical
price at a wall well before the reflection plane. The same floor
and the same prediction norm are used on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics
open Thermal.Exclusion.Delete.Exterior (radius_limit)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {w : ℕ → Site} {s : ℝ}
    {X : ℕ → Observable} {v : Point 2}

theorem shift_support (hn : Tendsto N u atTop)
    (hw : Tendsto (fun i => Stress.position (mesh (N i)) (w i)) u (𝓝 v)) (hv : ‖v‖ < s) :
    ∀ᶠ i in u, w i ∈ box ⌊s * N i⌋₊ := by
  have hs := (norm_nonneg v).trans_lt hv
  have hr := (Gap.PointSource.fraction_limit tendsto_id hs).comp hn
  filter_upwards [hw.norm.eventually_lt hr hv] with i hi
  have he : ‖Stress.position (mesh (N i)) (w i)‖ = (mesh (N i)).val * ‖w i‖ :=
    norm_sample_site _ _
  rw [he] at hi
  exact mem_box_norm.mpr (le_of_mul_le_mul_left hi.le (mesh (N i)).property)

theorem shift_price (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hx : PowerPrice u N X 3)
    (hw : Tendsto (fun i => Stress.position (mesh (N i)) (w i)) u (𝓝 v)) (hv : ‖v‖ < s) :
    ∃ M > (0 : ℝ), Priced ↑u (fun i => 8 * ⌊s * N i⌋₊) (fun i => shift (w i) (X i)) M := by
  have hs := (norm_nonneg v).trans_lt hv
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  obtain ⟨B, hB, hb⟩ := hx
  refine ⟨C * (B / s ^ 3), by positivity, ?_⟩
  filter_upwards [shift_support hn hw hv, hb _ hs,
    ((Gap.fraction_grows tendsto_id hs).comp hn).eventually_ge_atTop 2] with i hi hj hk
  change 2 ≤ ⌊s * N i⌋₊ at hk
  refine ⟨hj.1.translate _, ?_, (Gap.Tower.Secant.shift_cost hi hk hC (hc _ hk) hj.1 hj.2.1).trans
    (mul_le_mul_of_nonneg_left hj.2.2 hC.le)⟩
  intro σ τ h
  apply hj.2.1
  exact fun x hm => h _ (Critical.Cut.box_subset
    (by omega : ⌊s * N i⌋₊ + ⌊s * N i⌋₊ ≤ 8 * ⌊s * N i⌋₊) (Displacement.add_mem hi hm))

theorem shift_radius (hn : Tendsto N u atTop) (hs : 0 < s) :
    Tendsto (fun i => ((8 * ⌊s * N i⌋₊ : ℕ) : ℝ) / N i) u (𝓝 (8 * s)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using (radius_limit hn hs).const_mul 8


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
