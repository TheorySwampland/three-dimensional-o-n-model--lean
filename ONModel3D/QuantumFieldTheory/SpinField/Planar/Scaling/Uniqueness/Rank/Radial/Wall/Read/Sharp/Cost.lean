module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement

/-! The highest visible energy controls every fixed family of exterior
lattice errors. The quadratic term may depend on the smooth width.
There is no gap between the exponent in this bound and the exponent
of the limiting eigenvector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Thermal.Bond (Magnetic Vector Observable D D_pos D_antitone width direction)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn Weak Retained Approximation)
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u m : ℕ → ℕ} {Δ ρ K d : ℝ}
    {p : Ultrafilter ℕ} {s t : Spacing} {n : ℕ} {X : ℕ → Observable}
    {v w : Magnetic Q} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Thermal.Infrared.Correlation (tick tick_add tick_unit)
open Thermal.Bond (probe)

theorem dyadic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    {sc : Scales Q Δ} {Z : ℕ → space Q Δ} {y : space Q Δ}
    (hZ : ∀ j, Reader ν hS f h.pos p sc (clock j) (Z j))
    (hy : Tendsto (fun j => (tick j)^d • Z j) atTop (𝓝 y)) :
    ∃ B > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * ‖innerWall ν (clock j) (u i)‖ ≤ B := by
  let a := (tick 4)^d
  have ha : 0 < a := Real.rpow_pos_of_pos (tick_unit 4).1 _
  refine ⟨(‖y‖+1)/a+1,by positivity,?_⟩
  have hlate : Tendsto (fun j : ℕ => j+4) atTop atTop := tendsto_add_atTop_nat 4
  filter_upwards [hlate.eventually (hy.norm.eventually_le_const (lt_add_one _))] with j hj
  have hp := Real.rpow_pos_of_pos (tick_unit j).1 d
  have ht : (tick j)^d * ‖Z (j+4)‖ ≤ (‖y‖+1)/a := by
    rw [le_div_iff₀ ha]
    change ‖(tick (j+4))^d • Z (j+4)‖ ≤ _ at hj
    rw [norm_smul_of_nonneg (Real.rpow_nonneg (tick_unit _).1.le _),tick_add,
      Real.mul_rpow (tick_unit _).1.le (tick_unit _).1.le] at hj
    exact (show (tick j)^d * ‖Z (j+4)‖ * a = (tick j)^d*a * ‖Z (j+4)‖ by ring).trans_le hj
  let t : Spacing := ⟨(clock j).val/8,div_pos (clock j).property (by norm_num)⟩
  have he : half t = clock (j+4) := by
    apply Subtype.ext
    change tick j/8/2 = tick (j+4)
    rw [tick_add]
    norm_num [tick]
    ring
  have hu : t.val ≤ 1 := by
    change tick j / 8 ≤ 1
    linarith only [(tick_unit j).2]
  have hx : Reader ν hS f h.pos p sc (half t) (Z (j+4)) := he.symm ▸ hZ _
  filter_upwards [bound hν hS hf h hk hρ hr hK hm hu hx (inv_pos.mpr hp)] with i hi
  rw [innerWall_norm hν]
  refine (mul_le_mul_of_nonneg_left hi hp.le).trans ?_
  rw [mul_add,mul_inv_cancel₀ hp.ne']
  exact add_le_add_left ht _

theorem error {B C : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hb : 0 ≤ B) (hB : ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * ‖innerWall ν (clock j) (u i)‖ ≤ B)
    {Y : ℕ → ℕ → Observable}
    (hY : ∀ᶠ j in atTop, ∀ᶠ i in p,
      Far (u i) (clock j) (Y j i) ∧ ‖vector ν (Y j i)‖ ≤ C) :
    ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * |response ν (u i) (Y j i)| ≤ B*C := by
  filter_upwards [hB,hY] with j hj hj'
  filter_upwards [hj,hj'] with i hi hi'
  rw [hi'.1.pair hν]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..)
    (Real.rpow_nonneg (tick_unit j).1.le d)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hi hi'.2 (norm_nonneg _) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp
end
