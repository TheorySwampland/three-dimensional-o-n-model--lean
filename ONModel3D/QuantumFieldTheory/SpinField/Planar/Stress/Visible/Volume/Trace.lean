module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Bessel
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Trace of a positive radial contraction

For any orthonormal family the sum of diagonal entries is bounded by
a common sum over integer energies. No choice of an eigenbasis or
separability assumption enters the argument.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace
open Filter
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ}
    {ι : Type*} {e : ι → Space G Δ} {d : ℕ → ℝ}

theorem partial_trace (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hf : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p))
    (hd : ∀ j : ℕ, t^j * (Module.finrank ℝ (Band G Δ ((j+1 : ℕ) : ℝ)) : ℝ) ≤ d j)
    (he : Orthonormal ℝ e) (s : Finset ι) (n : ℕ) :
    (∑ i ∈ s, ⟪e i,flow G Δ t (e i)⟫_ℝ) ≤
      (∑ j ∈ Finset.range n, d j) + t^n * (s.card : ℝ) := by
  let _ : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p) := hf
  refine (Finset.sum_le_sum (s := s) fun i _ => layers hc ho ht n (e i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (bessel _ he s) (pow_nonneg ht.1.le j)).trans (hd j)
  · simp [he.norm_eq_one,mul_comm]

/-- A summable majorant of the integer counts suffices for trace class. -/
theorem trace_le (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ht : 0 < t) (hu : t < 1) (hf : ∀ p : ℝ, FiniteDimensional ℝ (Band G Δ p))
    (hd : ∀ j : ℕ, t^j * (Module.finrank ℝ (Band G Δ ((j+1 : ℕ) : ℝ)) : ℝ) ≤ d j)
    (hs : Summable d) (he : Orthonormal ℝ e) :
    Summable (fun i => ⟪e i,flow G Δ t (e i)⟫_ℝ) ∧
      (∑' i, ⟪e i,flow G Δ t (e i)⟫_ℝ) ≤ ∑' j, d j := by
  have h0 : 0 ≤ (fun i => ⟪e i,flow G Δ t (e i)⟫_ℝ) :=
    fun _ => flow_nonneg hc ho ⟨ht,hu.le⟩ _
  have h (s : Finset ι) : (∑ i ∈ s, ⟪e i,flow G Δ t (e i)⟫_ℝ) ≤ ∑' j, d j := by
    have hlim := hs.hasSum.tendsto_sum_nat.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu).mul_const (s.card : ℝ))
    rw [zero_mul,add_zero] at hlim
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      (partial_trace hc ho ⟨ht,hu.le⟩ hf hd he s)
  exact ⟨summable_of_sum_le h0 h,Real.tsum_le_of_sum_le h0 h⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
