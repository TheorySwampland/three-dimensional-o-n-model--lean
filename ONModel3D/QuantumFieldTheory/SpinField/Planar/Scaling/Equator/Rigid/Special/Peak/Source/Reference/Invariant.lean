module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the internally averaged and centered pair can couple to
an internally invariant observable. The strict even prediction estimate gives a uniform
gain greater than one inverse distance in the trace quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Frame (traceWord)
open Threshold (axial axial_pos)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price
  reduced_mean pairing_average shift_scalar two_box)
open WallFilter (Reading)

variable {F : Frame} {w r : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : ℝ}

theorem centered_pair_invariant (hν : IsFreeBoundaryState betaChi F.ν)
    (h : Displacement.Invariant F.A) (ha : Reading F.ν b F.A) (w : ℕ) (z : Site) :
    F.traceTerm (site w) z =
      Gap.pairing F.ν (reduced F.ν (traceWord (site w))) (shift z F.A) /
        (axial F.ν w / 2) := by
  have hu := trace_bounded (site w)
  have hc : IsScalarProbe F.A := ⟨ha.bounded, ⟨_, ha.support⟩, h⟩
  have hp := shift_scalar z hc
  have he := (Displacement.shift_mean hν hc.bounded.1 z).trans ha.mean_zero
  rw [Frame.traceTerm, trace_integral hν]
  congr 1
  rw [mul_comm]
  change Gap.pairing F.ν (traceWord (site w)) (shift z F.A) = _
  rw [pairing_average hν hu hp]
  simp only [Gap.pairing, reduced, Mesh.Grid.centered, sub_mul]
  rw [integral_sub ((hu.internalAverage.mul hp.bounded).integrable F.ν)
    ((hp.bounded.integrable F.ν).const_mul _), integral_const_mul, he, mul_zero, sub_zero]

def RemoteInvariant (ν : ProbabilityMeasure (SpinConfiguration 2)) (k N : ℕ) (q C : ℝ) :=
  ∀ ⦃F : Frame⦄, F.ν = ν → ∀ ⦃w r : ℕ⦄, N ≤ w → k*w ≤ r →
    ∀ ⦃b : ℝ⦄, ⌊b⌋₊ ≤ r → Displacement.Invariant F.A → Reading F.ν b F.A →
    ∀ z : Site, 10 * ((r:ℝ)+r) < ‖z‖ →
      |F.traceTerm (site w) z| ≤ C * ((w:ℝ)/r)^q * prediction F.A r

theorem remote_invariant (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k N : ℕ) (q C : ℝ), 0 < k ∧ 64 ≤ N ∧ 1 < q ∧ 0 < C ∧ RemoteInvariant ν k N q C := by
  obtain ⟨q, B, k, hq, hB, hk, hg⟩ := Gap.Infinity.gain hν Current.bounded_twist
  obtain ⟨D, hD, hd⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨T, hT, ht⟩ := trace_price hν
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  refine ⟨k*64, max 64 N, q, D^2 * B * (64:ℝ)^q * ((1+D) * T), by positivity,
    le_max_left .., hq, by positivity, ?_⟩
  intro F hF w r hw hr b hb h ha z hz
  have hw' : 64 ≤ w := (le_max_left ..).trans hw
  have hn : N ≤ w := (le_max_right ..).trans hw
  rw [Nat.mul_assoc] at hr
  have hu : 64*w ≤ r := (Nat.le_mul_of_pos_left _ hk).trans hr
  have hb' : 2 ≤ 64*w := by omega
  have hu' := trace_bounded (site w)
  have hs := trace_support w
  have hi := reduced_invariant ν (show IsCylinderProbe (traceWord (site w)) from ⟨hu', _, hs⟩)
  have hp := hN (64*w) (by omega) _ (reduced_bounded ν hu') (reduced_support ν hs) hi
    (reduced_mean ν hu') r hr
  have hm := (reduced_price hd hD hb' hu' hs).trans
    (mul_le_mul_of_nonneg_left (ht w hw') (by positivity))
  have hl := two_box hd (by omega : 2 ≤ r) hz (reduced_bounded ν hu') ha.bounded
    (dependsOn_box_mono hu (reduced_support ν hs)) (dependsOn_box_mono hb ha.support)
    (hp.trans (mul_le_mul_of_nonneg_left hm (by positivity))) le_rfl
  rw [centered_pair_invariant (by rwa [hF]) h ha, hF, abs_div, abs_of_pos (half_pos (axial_pos hν _))]
  refine (div_le_div_of_nonneg_right hl (half_pos (axial_pos hν _)).le).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc (64:ℝ) (w:ℝ) (r:ℝ),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 64) (by positivity)]
  have hc := axial_pos hν w
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
