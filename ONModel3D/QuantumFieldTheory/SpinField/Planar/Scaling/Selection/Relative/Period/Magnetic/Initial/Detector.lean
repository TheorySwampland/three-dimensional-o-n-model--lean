module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Remote
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized exterior magnetic test recovers the scalar coordinate
of a local measure. The decay of the whole residual operator controls
the limit for every normal input, including nonatomic ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical Filter
open Slot (Mass Local)
open Reference (Reader)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Cell Detector coefficient)
open Letter.Packet.Field.Radial (System)
open Letter.Packet.Field (marker)
open Letter.Packet.Sensor (D)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Fusion.Odd (Full)
open scoped Topology

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u Δ σ : ℝ}
    (R : Report.Replacement F u Δ σ)
    (L : Table.Map (Local F u))

def projected (Y : Fin 2 → Mass F u) (i : Fin 2) (n : ℕ) :=
  R.main n i R.base (R.first R.base Y) + R.residual n R.base (Y i)

theorem residual_limit (hb : 1 < F.ratio.val) (hs : 0 < σ) (M : Mass F u) :
    Tendsto (fun n => (F.ratio.val^Δ)^n * N.eval _ (R.residual n R.base M) L)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,he⟩ := R.decay
  let r := F.ratio.val^Δ * (F.ratio.val^(Δ+2*σ))⁻¹
  have hr : r = F.ratio.val^(-(2*σ)) := by
    unfold r
    rw [← Real.rpow_neg F.ratio.property.le,← Real.rpow_add F.ratio.property]
    congr 1
    ring
  have ht : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) := by
    rw [hr]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_pos_of_pos F.ratio.property _).le
      (Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr (by positivity)))
  have hh := ht.mul_const (C * ‖M‖ * ‖L‖)
  rw [zero_mul] at hh
  refine squeeze_zero_norm (fun n => ?_) hh
  have hd := Real.rpow_pos_of_pos F.ratio.property Δ
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hd.le _)]
  refine (mul_le_mul_of_nonneg_left ((N.norm_pair _ L).trans
    (mul_le_mul_of_nonneg_right ((R.residual n R.base).le_of_opNorm_le (he n) M)
      (norm_nonneg _))) (pow_nonneg hd.le n)).trans_eq ?_
  unfold r
  rw [mul_pow]
  ring

theorem scalar_limit (hb : 1 < F.ratio.val) (hs : 0 < σ)
    (Y : Fin 2 → Mass F u) (i : Fin 2) (hl : N.eval _ (R.leg i R.base) L = 1) :
    Tendsto (fun n : ℕ => (F.ratio.val^n)^Δ * N.eval _ (projected R Y i n) L)
      atTop (𝓝 (R.first R.base Y)) := by
  have ht := (residual_limit R L hb hs (Y i)).const_add (R.first R.base Y)
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  rw [← Real.rpow_natCast_mul F.ratio.property.le,mul_comm (n:ℝ),
    Real.rpow_mul_natCast F.ratio.property.le]
  simp only [projected,Report.Replacement.main_apply,R.initial,map_add,map_smul,
    _root_.smul_apply,_root_.add_apply,smul_eq_mul,hl,mul_one,mul_add,inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Real.rpow_pos_of_pos F.ratio.property Δ).ne')]

variable {Q : FieldLaw 2} {B : ℕ} {d : ℝ} {φ : Group3 →* Equiv.Perm A}
    {W : Reader (A × Tag.Bits)} {Y : A × Tag.Bits → Mass F u}

def Detects (Q : FieldLaw 2) (B : ℕ) (ψ : RealTest) (i : Fin 2)
    (Y : A × Tag.Bits → Mass F u) (W : Reader (A × Tag.Bits)) : Prop :=
  ∀ n : ℕ, N.eval _ (projected R (Report.colors Tag.mark Y) i n) L =
    ∫ ω, marker W i (D Δ ((B^n-1)/2) ω) * ω (componentTest i ψ)
      ∂(normalizedLaw Q).toMeasure

theorem calibrated (s : System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hf : Full (normalizedKernel Q) Δ) (hd : 0 ≤ Δ) (hs : 0 < σ)
    (hB : 1 < B) (hodd : _root_.Odd B) (he : F.ratio.val = B)
    (a : Detector d) (i : Fin 2) (hl : N.eval _ (R.leg i R.base) L = 1)
    (hw : Cell (bits φ) W) (h : Detects R L Q B (a.probe Δ) i Y W) :
    R.scalar Tag.mark R.base Y = coefficient s W := by
  have hb : 1 < F.ratio.val := by rw [he]; exact_mod_cast hB
  have ht := scalar_limit R L hb hs (Report.colors Tag.mark Y) i hl
  refine tendsto_nhds_unique (ht.congr fun n => ?_) (hw.remote s ho hf hd hB hodd i a)
  rw [h n,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
