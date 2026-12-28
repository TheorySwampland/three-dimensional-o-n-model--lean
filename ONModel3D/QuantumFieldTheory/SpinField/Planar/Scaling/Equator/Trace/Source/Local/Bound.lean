module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Contact

/-! A bound on each signed table curl using first differences of
the individual marked leg and second differences of the magnetic
packet. No regularity of lattice translates of the tensor is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Difference (delta step)
open Selection.Observation.Estimate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {C : ℝ}
    {U : Discrete.Raw} (B : Finset Site) (W : Fin n → Site → ℝ)
    (l : Fin n → Fin 2)

def variation (ν : ProbabilityMeasure (SpinConfiguration 2)) (i j : Fin 3) (y : Site) :=
  ∑ k, bracket (fun z => if z ∈ B then W k z else 0) (signal ν B W l k) i j y

theorem contact_curl (i j : Fin 3) (y : Site) :
    delta i (contact B W l ν j) y - delta j (contact B W l ν i) y =
      variation B W l ν i j y - variation B W l ν j i y := by
  unfold variation bracket
  simp only [Difference.commute i j, Finset.sum_sub_distrib]
  simp only [contact, delta, Finset.sum_sub_distrib]
  abel

theorem variation_bound (hν : IsFreeBoundaryState betaChi ν) (i j : Fin 3) (y : Site) :
    |variation B W l ν i j y| ≤ price B W l ν i j y := by
  unfold variation price
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
    bracket_le _ _ _ _ _ (signal_delta B W l hν k j))

def strain (i k : Fin 3) := difference i (difference k (packet B W l))

def energy (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) :=
  ∑ k, size ν (strain B W l i k)

theorem tensor_delta (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C)
    (i j : Fin 3) (y : Site) :
    delta i (Difference.flux (tensor B W l ν U) j) y =
      ∑ k, read ν (fun σ => U σ k j) (strain B W l i k) y := by
  have he (k : Fin 3) :
      delta i (delta k (tensor B W l ν U k j)) y =
        read ν (fun σ => U σ k j) (strain B W l i k) y := by
    have hx := (hU.state k j).1
    have hm := hU.measurable k j
    change delta i (delta k (read ν (fun σ => U σ k j) (packet B W l))) y = _
    have hv := continuous_packet B W l
    have hd : delta k (read ν (fun σ => U σ k j) (packet B W l)) =
        read ν (fun σ => U σ k j) (difference k (packet B W l)) :=
      funext fun _ => delta_read hν hm hx hv _ _
    rw [hd]
    exact delta_read hν hm hx (continuous_difference hv _) _ _
  simp only [← he, Difference.flux, Difference.divergence, delta, Finset.sum_sub_distrib]

theorem tensor_bound (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C)
    (i j : Fin 3) (y : Site) :
    |delta i (Difference.flux (tensor B W l ν U) j) y| ≤ C * energy B W l ν i := by
  rw [tensor_delta B W l hν hU, energy, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact (read_bound hν (hU.measurable k j) (hU.state k j).1
    (continuous_difference (continuous_difference (continuous_packet B W l) k) i) y).trans
    (mul_le_mul_of_nonneg_right (hU.state k j).2 (Real.sqrt_nonneg _))

def allowance (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (i j : Fin 3) (y : Site) :=
  price B W l ν i j y + price B W l ν j i y +
    (C * energy B W l ν i + C * energy B W l ν j)

theorem curl_bound (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (i j : Fin 3) (y : Site) :
    |curl B W l ν U i j y| ≤ allowance B W l ν C i j y := by
  have he : curl B W l ν U i j y =
      (variation B W l ν i j y - variation B W l ν j i y) +
      (delta i (Difference.flux (tensor B W l ν U) j) y -
        delta j (Difference.flux (tensor B W l ν U) i) y) := by
    rw [← contact_curl]
    simp only [curl, delta, field]
    abel
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (variation_bound B W l hν i j y)
      (variation_bound B W l hν j i y)))
    ((abs_sub _ _).trans (add_le_add (tensor_bound B W l hν hU i j y)
      (tensor_bound B W l hν hU j i y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
