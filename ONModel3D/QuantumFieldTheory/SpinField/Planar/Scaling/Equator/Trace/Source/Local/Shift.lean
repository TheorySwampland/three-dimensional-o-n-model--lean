module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Aggregate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average

/-! Moving the whole signed probe in the opposite direction to the
sensor. The constant magnetic contact cancels from the difference
of the two tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate.Discrete (Raw)
open Construction.Displacement (average average_apply)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open QFTInfra.LatticeMaximalCorrelation (shift_zero)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U V : Raw} {r s l : ℕ} {C D : ℝ}

theorem bound_of_reference (hU : Construction.Mesh.Local ν U r C) (P Q : Probe) :
    |evaluate hU P| ≤ |evaluate hU Q| + cost ν C (P - Q) := by
  have hb := bound hU (P - Q)
  rw [map_sub] at hb
  simpa only [sub_add_cancel] using
    (abs_add_le (evaluate hU P - evaluate hU Q) (evaluate hU Q)).trans
      ((add_le_add hb le_rfl).trans_eq (add_comm _ _))

def shift (P : Probe) (u : Site) : Probe :=
  (P.1, fun i j => ⟨move (-u) (P.2 i j), continuous_move (P.2 i j).continuous _⟩)

def modulus (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : Probe) (u : Site) : ℝ :=
  ∑ i, ∑ j, size ν ((shift P u).2 i j - P.2 i j)

theorem bound_of_shift (hU : Construction.Mesh.Local ν U r C) (P : Probe) (u : Site) :
    |evaluate hU (shift P u) - evaluate hU P| ≤ C * modulus ν P u := by
  have h := bound hU (shift P u - P)
  rw [map_sub, cost, Prod.fst_sub, show (shift P u).1 = P.1 from rfl, sub_self, abs_zero,
    zero_add] at h
  exact h

theorem entry_average (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (P : Probe) (i j : Fin 3)
    (l : ℕ) :
    (∫ σ, average (box l) id (fun τ => U τ i j) σ * P.2 i j σ ∂ν.toMeasure) =
      ((box l).card : ℝ)⁻¹ * ∑ u ∈ box l,
        ∫ σ, U σ i j * (shift P u).2 i j σ ∂ν.toMeasure := by
  have hi (u : Site) : Integrable (fun σ => move u (fun τ => U τ i j) σ * P.2 i j σ)
      ν.toMeasure := Local.integrable hν (hU.state i j).1 (P.2 i j).continuous u
  simp only [average_apply, id_eq, mul_assoc, Finset.sum_mul, integral_const_mul,
    integral_finsetSum _ (fun u _ => hi u)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_)
  have h := shift_read hν (hU.measurable i j) (P.2 i j).continuous 0 u
  simp only [zero_add, read, shift_zero] at h
  exact h

theorem evaluate_average (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (hV : Construction.Mesh.Local ν V s D)
    (ha : ∀ σ i j, V σ i j = average (box l) id (fun τ => U τ i j) σ)
    (P : Probe) :
    evaluate hV P =
      ((box l).card : ℝ)⁻¹ * ∑ u ∈ box l, evaluate hU (shift P u) := by
  have hc : ((box l).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, by simp [mem_box_norm]⟩)).ne'
  simp only [evaluate_eq, ha, entry_average hν hU P, ← Finset.mul_sum,
    show ∀ u, (shift P u).1 = P.1 from fun _ => rfl, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
  congr 2
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe
end
