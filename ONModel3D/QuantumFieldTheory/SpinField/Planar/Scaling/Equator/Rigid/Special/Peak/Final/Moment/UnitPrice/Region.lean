module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common large price covers both small real tests, the field center and the length threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

namespace Ready
include h

theorem free : IsFreeBoundaryState betaChi F.ν := h.optics.free

theorem positive : 0 < a := h.packet.slice.size

theorem cap : 0 < F.ρ := by
  obtain ⟨_,hx,-⟩ := h.packet.common
  exact hx.ready.smooth

theorem bounded : IsBoundedObservable F.A := by
  have hp := mul_nonneg G.rate.le h.packet.depth
  exact (h.packet.primitive.reading 1
    ⟨exp_le_one_iff.mpr (neg_nonpos.mpr hp),one_le_exp hp⟩).bounded

theorem one : 1 ≤ K := by linarith only [h.start]

include u

theorem basic :
    1 ≤ ρ⁻¹ ∧ 1 ≤ ρ^(-2*p) ∧ ρ^(-p) ≤ ρ^(-2*p) := by
  have he := h.packet.exponent
  exact ⟨(one_le_inv₀ u.unit.1).mpr u.unit.2,(rpow_zero ρ).symm.trans_le
    (rpow_le_rpow_of_exponent_ge u.unit.1 u.unit.2 (by linarith only [he])),
    rpow_le_rpow_of_exponent_ge u.unit.1 u.unit.2 (by linarith only [he])⟩

theorem outer_size :
    K ≤ light K C p ρ L ∧ Chart.ceiling D ρ p ≤ light K C p ρ L := by
  have hv := one_le_rpow u.size (zero_le_one.trans h.cost)
  have hm := le_mul_of_one_le_right (zero_le_one.trans h.one) hv
  exact ⟨hm.trans (le_mul_of_one_le_right ((zero_le_one.trans h.one).trans hm)
    (h.basic u).2.1),mul_le_mul_of_nonneg_right (h.shift.trans hm)
      (zero_le_one.trans (h.basic u).2.1)⟩

theorem region :
    depth c ≤ medium K C L c ∧ medium K C L c ≤ safe K C p ρ L c ∧
    light K C p ρ L ≤ safe K C p ρ L c ∧ ρ^(-p) ≤ light K C p ρ L := by
  obtain ⟨-,hi,hv⟩ := h.basic u
  have he := depth_one c
  have ht := u.size
  have hk := h.one
  have hc := h.cost
  have ho := one_le_mul_of_one_le_of_one_le ht he
  have hm := one_le_mul_of_one_le_of_one_le hk (one_le_rpow ho (zero_le_one.trans hc))
  have hy := one_le_mul_of_one_le_of_one_le hk (one_le_rpow ht (zero_le_one.trans hc))
  simp only [medium,safe,light]
  exact ⟨(le_mul_of_one_le_left (zero_le_one.trans he) ht).trans
    (((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le ho hc)).trans
      (le_mul_of_one_le_left (by positivity) hk)),le_mul_of_one_le_right (zero_le_one.trans hm) hi,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_le_rpow (zero_le_one.trans ht)
      (le_mul_of_one_le_right (zero_le_one.trans ht) he) (zero_le_one.trans hc))
      (zero_le_one.trans hk)) (zero_le_one.trans hi),
    hv.trans (le_mul_of_one_le_left (zero_le_one.trans hi) hy)⟩

theorem covers : safe K C p ρ L c ≤ high K C ρ L c x ∧ depth x ≤ high K C ρ L c x := by
  have ht := u.size
  have hk := h.one
  have hc := h.cost
  have hρ := (h.basic u).1
  have hx := depth_one x
  have hd := depth_one c
  have hp := u.unit.1
  have hh := h.small
  have he : ρ^(-2*p) ≤ (ρ⁻¹)^C := by
    rw [inv_rpow hp.le,← rpow_neg hp.le]
    exact rpow_le_rpow_of_exponent_ge hp u.unit.2 (by linarith only [hh,hc])
  have hm : ρ⁻¹*(L*depth c) ≤ radius ρ L c x := by
    rw [radius,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (inv_pos.mpr hp).le hx) (by positivity)) (by positivity)
  constructor
  · rw [safe,medium,high,mul_assoc,mul_comm _ (ρ^(-2*p))]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ (L*depth c)^C)).trans ?_) (zero_le_one.trans hk)
    rw [← mul_rpow (by positivity) (by positivity)]
    exact rpow_le_rpow (by positivity) hm (zero_le_one.trans hc)
  have hu : depth x ≤ radius ρ L c x :=
    ((le_mul_of_one_le_left (zero_le_one.trans hx) hρ).trans
      (le_mul_of_one_le_right (by positivity) ht)).trans (le_mul_of_one_le_right (by positivity) hd)
  exact hu.trans (((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le (hx.trans hu) hc)).trans
    (le_mul_of_one_le_left (rpow_nonneg (zero_le_one.trans (hx.trans hu)) _) hk))

end Ready
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
