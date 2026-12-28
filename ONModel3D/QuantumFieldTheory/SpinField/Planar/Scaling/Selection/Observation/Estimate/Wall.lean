module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! Evaluate the tensor chosen at time t on another free wall s.
The comparison error is the free prediction of the actual centered
difference of the two tensors, in the units of the new wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Speed (spacing)
open Equator.Peak.Wall (terminal)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)

def price (U : Raw) (s : ℝ) : ℝ :=
  ∑ j, prediction (vector (spacing s) U j) (terminal s)

theorem price_eq (U : Raw) (s : ℝ) :
    price U s = Real.exp s ^ 4 * ∑ j, prediction (Displacement.divergence U j) (terminal s) :=
  signal_eq (fun _ => U) s

theorem price_nonneg (U : Raw) (s : ℝ) : 0 ≤ price U s :=
  signal_nonneg (fun _ => U) s

theorem vector_sub (a : Spacing) (U V : Raw) (j : Fin 3) :
    vector a (U - V) j = vector a U j - vector a V j := by
  simp only [vector, Displacement.divergence, ← smul_sub, ← Finset.sum_sub_distrib]
  apply congrArg (a.val⁻¹ ^ 4 • ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  change Displacement.central i ((fun σ => U σ i j) - (fun σ => V σ i j)) = _
  simp only [Displacement.central, shift_sub, smul_sub]
  abel

theorem price_le {U V : Raw} (hu : ∀ i j, Measurable (fun σ => U σ i j))
    (hv : ∀ i j, IsBoundedObservable (fun σ => V σ i j)) (s : ℝ) :
    price U s ≤ price V s + price (U - V) s := by
  have hm (i j : Fin 3) (z : Site) :
      Measurable (QFTInfra.LatticeMaximalCorrelation.shift z (fun σ => U σ i j)) := by
    have ht : Measurable (QFTInfra.LatticeMaximalCorrelation.translate (S := Spin 2) z) :=
      Measurable.of_eval fun y => measurable_pi_apply (z + y)
    exact (hu i j).comp ht
  have hw (j : Fin 3) : Measurable (vector (spacing s) U j) := by
    apply Measurable.const_smul
    simp only [Displacement.divergence, Displacement.central]
    exact Finset.univ.measurable_sum fun i _ =>
      ((hm i j (Displacement.step i)).sub (hm i j (-Displacement.step i))).const_smul ((2 : ℝ)⁻¹)
  rw [price, price, price, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hy := bounded_vector hv (spacing s) j
  have he := prediction_add_le_of_measurable ((hw j).sub hy.1) hy (terminal s)
  rw [sub_add_cancel, add_comm] at he
  rw [vector_sub]
  exact he

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {a : Spacing} {P : Partition a}
    {l : Fin n → Fin 2} {f : Fin n → RealTest} {U : Raw} {b d : ℝ → ℝ}
    {t₀ t κ τ L C E F : ℝ}

/-- Change the local prediction separately at every active shell. -/
theorem Partition.Controls.change (h : P.Controls ν U l f b t₀ t κ τ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C) (hE : E ≤ F)
    (hd : ∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L → b s + E ≤ d s + F) :
    P.Controls ν U l f d t₀ t κ τ L C F := by
  obtain ⟨W, m, hcov, hw, hl⟩ := h
  refine ⟨W, m, hcov, hw.trans (mul_le_mul_of_nonneg_left hE hC), ?_⟩
  intro x hx j k hk z hz
  obtain ⟨s, hs, hg, hb⟩ := hl x hx j k hk z hz
  exact ⟨s, hs, hg, hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hd k hk s hs hg) (Real.exp_pos _).le)
      (mul_nonneg hC ((NonGaussian.Mesh.input_of_free hν).positive n m x)))⟩

theorem Partition.Controls.wall {V : ℝ → Raw}
    (h : P.Controls ν (V t) l f (price (V t)) t₀ t κ τ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C) (hE : E ≤ F)
    (hu : ∀ i j, Measurable (fun σ => V t σ i j))
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V s σ i j))
    (hd : ∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L → price (V t - V s) s + E ≤ F) :
    P.Controls ν (V t) l f (signal V) t₀ t κ τ L C F := by
  refine h.change hν hC hE fun k hk s hs hg => ?_
  have hc := price_le hu (hv s hs) s
  exact (add_le_add hc le_rfl).trans (by
    rw [add_assoc]
    exact add_le_add le_rfl (hd k hk s hs hg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end
