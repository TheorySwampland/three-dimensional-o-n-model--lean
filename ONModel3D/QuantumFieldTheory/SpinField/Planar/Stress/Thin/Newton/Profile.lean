module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.HeatPair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Topology.Order.Monotone

/-!
# The short-distance endpoint and its exclusion

The weighted kernel has a finite limit from the right. A second limit
field with this value at each integer and reciprocal integer must have
the exact Newton covariance at all positive radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

open NonGaussian StatisticalMechanics
variable {P : FieldLaw 1} {C : ℝ → ℝ} {B a : ℝ}

theorem endpoint (h : Covariance.Radial P C B) (ha : Covariance.Axis C) :
    ∃ c : ℝ, C 1 ≤ c ∧ Tendsto (weighted C) (𝓝[>] 0) (𝓝 c) := by
  have hb : BddAbove (weighted C '' Set.Ioi 0) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (weighted_bound h ht).2
  exact ⟨_, by simpa only [weighted, one_mul] using
      (le_csSup hb (Set.mem_image_of_mem (weighted C) (Set.mem_Ioi.mpr zero_lt_one))),
    (weighted_antitone h ha).tendsto_nhdsGT hb⟩

/-- Probes at the endpoints of nested annuli. -/
def edge (m : ℕ) (b : Bool) : ℝ :=
  if b then (m : ℝ) + 1 else ((m : ℝ) + 1)⁻¹

theorem edge_pos (m : ℕ) (b : Bool) : 0 < edge m b := by
  unfold edge
  split <;> positivity

theorem constant_of_edges (hm : AntitoneOn (weighted C) (Set.Ioi 0))
    (he : ∀ m b, weighted C (edge m b) = a) {r : ℝ} (hr : 0 < r) :
    weighted C r = a := by
  obtain ⟨m, h₁⟩ := exists_nat_gt r
  obtain ⟨n, h₂⟩ := exists_nat_gt r⁻¹
  have hu : r ≤ edge m true := by simp only [edge, ite_true]; linarith
  have hl : edge n false ≤ r := by
    change ((n : ℝ) + 1)⁻¹ ≤ r
    exact (inv_le_comm₀ (by positivity) hr).mpr (by linarith)
  exact le_antisymm ((hm (edge_pos n false) hr hl).trans_eq (he _ _))
    ((he m true).symm.trans_le (hm hr (edge_pos m true) hu))

theorem newton_of_edges (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    (he : ∀ m b, weighted C (edge m b) = a) : PairLaw P (4 * Real.pi * a) := by
  intro f g hf hg
  rw [h.pair _ _ hf hg, newtonPair, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Spectral.ae_point_pair_ne] with p hp
  have hr : 0 < Interaction.radius (p.2 - p.1) :=
    Geometry.radius_pos (sub_ne_zero.mpr hp.symm)
  have hs : Real.sqrt (∑ i, (p.1 i - p.2 i)^2) = Interaction.radius (p.2 - p.1) := by
    unfold Interaction.radius
    congr 1
    exact Finset.sum_congr rfl fun i _ => sub_sq_comm _ _
  rw [hs, ← constant_of_edges (weighted_antitone h ha) he hr, weighted]
  field_simp

theorem no_positive_edges {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop)
    (hl : Law.Limit ν s q P) (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    (ht : SeparatedTilts P) (hm : Wick.HasLocalMoment P) (hp : 0 < a)
    (he : ∀ m b, weighted C (edge m b) = a) : False := by
  have hz := (newton_of_edges h ha he).zero (by positivity) ht hl.moment
    (hl.cluster hν hs hq) hl.center hm
  exact (by positivity : 0 < 4 * Real.pi * a).ne' hz

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
