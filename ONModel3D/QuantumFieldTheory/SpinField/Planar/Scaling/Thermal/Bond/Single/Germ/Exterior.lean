module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Screen

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Support

/-! The exterior magnetic dipole avoids the translated ball of every edge
in a fixed finite comparison family when the integer mesh is fine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open NonGaussian.Height (point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Infrared (Dipole)

def Beyond (A : Dipole) : Prop :=
  ∀ x, ‖x‖ ≤ 1/2 → A.1 x = 0 ∧ A.2 x = 0

variable {A H : Dipole} {n : ℕ} {b : Spacing}

theorem sample_detached (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    (ho : Beyond A) {e : LatticeBond} (he : ‖point e.1‖ ≤ (n:ℝ)/4) :
    detached e ((n:ℝ)/4) (Infrared.sample hS z (reciprocal n hn) A) := by
  intro σ τ heq
  refine Infrared.sample_congr hS z _ _ (fun x hx => ho _ ?_)
  have hi : ‖point (x-e.1)‖ < (n:ℝ)/4 := lt_of_not_ge fun hl => hx (heq x hl)
  rw [point_diff] at hi
  have ht := norm_le_norm_sub_add (point x) (point e.1)
  refine (Collision.norm_le_radius _).trans ?_
  change Critical.Interaction.radius (fun i => (reciprocal n hn).val * (x i:ℝ)) ≤ 1/2
  rw [radius_sample hn,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [ht,hi,he]

theorem sample_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) (hp : A.Admissible) (e : LatticeBond) :
    0 ≤ mixedCov ν (bondValue 2 e) (Infrared.sample hS z a A) := by
  rw [sample_spread hS z a hp,spread,mixedCov_sum_right]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (price_nonneg z a hp _) (edge_nonneg hν _ _ _)

theorem predict_finset (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (E : Finset LatticeBond) (hu : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ H : Dipole, H.Admissible → Beyond H →
      let Y := Infrared.sample hS z (reciprocal n hn) H
      (∑ e ∈ E, (mixedCov ν (bondValue 2 e) Y)^(1-δ)) ≤
        E.card * (D ν (width 1 n) * rms ν Y)^(1-δ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(eventually_all_finset E).mpr (fun e _ => ht.eventually (eventually_ge_atTop (4*‖point e.1‖)))]
    with n h hn H hp ho
  intro Y
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun e he => Real.rpow_le_rpow (sample_nonneg hν hS z _ hp e) ?_ (sub_nonneg.mpr hu.le)
  rw [width,one_mul]
  exact edge_bound hν (sample_detached hS z hn ho (by linarith only [h e he]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
