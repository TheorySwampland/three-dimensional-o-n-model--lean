module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Sized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Reflection

/-! The two uniform envelopes for a track. A self-pairing after
reflection also bounds the norm of the continuum sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

namespace Track

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Track α X) (B : Track α Y) (r : Mesh ν K Δ α)

theorem fee_pos (x : X) : 0 < A.fee x := by
  obtain ⟨_,_,h⟩ := A.paid
  exact inv_pos.mpr (Finset.prod_pos fun i _ => (h x).pos i)

theorem pair_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x y,
    r.pair i (A.sheet x) (B.sheet y) ≤ C * (A.fee x * B.fee y) := by
  obtain ⟨M,hm,ht⟩ := A.joined B r.lower
  obtain ⟨L,hl,hb⟩ := A.masses B r.dimension
  obtain ⟨C,hC,hk⟩ := r.tariff hm hl (A.n + B.n)
  refine ⟨C,hC,?_⟩
  filter_upwards [hk] with i hi
  intro x y
  have h := hi _ (Fin.append (A.d x) (B.d y))
    (joined_injective (A.sheet x) (B.sheet y)) (ht x y) (hb x y)
  rw [Fin.prod_univ_add] at h
  simp only [Fin.append_left,Fin.append_right,mul_inv] at h
  rw [r.pair_eq,fee,fee]
  exact (div_le_iff₀ zero_lt_two).mpr (by
    rw [mul_two]
    exact add_le_add (h _) (h _))

include r in
theorem value_bound (g : Geometry K Δ) : ∃ C : ℝ, 0 < C ∧ ∀ x,
    ‖(A.sheet x).value K Δ‖ ≤ C * A.fee x := by
  obtain ⟨C,hC,hb⟩ := A.pair_bound A r
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,fun x => ?_⟩
  have ht := le_of_tendsto (r.pair_limit g (A.sheet x) (A.sheet x))
    (hb.mono fun _ hi => hi x x)
  rw [real_inner_self_eq_norm_sq] at ht
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (A.fee_pos x).le)
  rw [mul_pow,Real.sq_sqrt hC.le,sq (A.fee x)]
  exact ht

end Track

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
