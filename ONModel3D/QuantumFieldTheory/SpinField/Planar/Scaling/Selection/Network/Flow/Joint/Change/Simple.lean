module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Formal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Array
import Mathlib.Tactic.NormNum

/-! A vector fixed by any positive integral power of the
compensated radial dilation has energy three. Thus the real
recurrence on invariant coordinates is simple for every period. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Critical
open Equator.Rigid (normalizedKernel)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed fixedEigen fixed_closed)
open Letter.Period Letter.Period.Magnetic
open Stress.Insertion.Radial (UnitRadius flow flow_one flow_mul)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Classical Matrix

variable {Q : FieldLaw 2} {Δ B : ℝ} (s : Spectrum Q Δ)
    {κ τ : Type} [Fintype κ] [Fintype τ]
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {P : (κ → ℝ) →L[ℝ] τ → ℝ} {S : (τ → ℝ) →L[ℝ] κ → ℝ}

theorem periodic (hB : 1 < B)
    (h : Slice (fixed s.system s.orthogonal) (radial (normalizedKernel Q) Δ B) f g P S)
    {p : ℕ} (hp : p ≠ 0) (x : fixed s.system s.orthogonal)
    (hx : ((B^3 • h.step)^p) x = x) : (B^3 • h.step) x = x := by
  have ht : UnitRadius B⁻¹ :=
    ⟨inv_pos.mpr (one_pos.trans hB),inv_le_one_of_one_le₀ hB.le⟩
  have hm (n : ℕ) : ((h.step^n) x).val = radial (normalizedKernel Q) Δ (B^n) x.val := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero,radial,inv_one,flow_one s.system.geometry.conformal
        s.system.geometry.bounded]
      rfl
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply]
      change radial (normalizedKernel Q) Δ B ((h.step ^ n) x).val = _
      rw [ih,radial,radial,radial,pow_succ',mul_inv,← inv_pow,flow_mul
        s.system.geometry.conformal s.system.geometry.bounded ht ⟨pow_pos ht.1 n,pow_le_one₀ ht.1.le ht.2⟩]
  have he := congrArg Subtype.val hx
  have hw (n : ℕ) : ((B^3 • h.step)^n) x = (B^3)^n • (h.step^n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' _ n,pow_succ' _ n,pow_succ' _ n,ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply,ih,_root_.smul_apply,map_smul,smul_smul]
      rfl
  rw [hw] at he
  change (B^3)^p • ((h.step^p) x).val = x.val at he
  rw [hm,← pow_mul,Nat.mul_comm,pow_mul] at he
  have hd := radial_fixed_iff (x := x.val) s.system (one_lt_pow₀ hB hp) (show (3:ℝ) < 44 by norm_num)
  have hd' := radial_fixed_iff (x := x.val) s.system hB (show (3:ℝ) < 44 by norm_num)
  rw [Real.rpow_ofNat] at hd hd'
  exact Subtype.ext (hd'.mpr (hd.mp he))

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace τ]
    [DiscreteMeasurableSpace τ] {r : ℕ} (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis τ ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}

theorem calibrated_simple (A : Calibration s e u y F N k f g D)
    (h : Slice (fixed s.system s.orthogonal) (radial (normalizedKernel Q) Δ F.ratio.val)
      f g (Invariant.fold s e u) (Invariant.spread s e u)) {p : ℕ} (hp : p ≠ 0) :
    Pole.Simple (Channel.coefficient (F.ratio.val^3 • h.step) h.inner h.outer (h.dual D))
      A.data.project p := by
  let _ : CompleteSpace (fixed s.system s.orthogonal) :=
    (fixed_closed s.system s.orthogonal).completeSpace_coe
  have hb := one_lt_pow₀ F.period_gt F.long_pos
  refine Pole.simple (Invariant.channel s e u y hb h A.control) hp (periodic s hb h hp) ?_
  have he := A.data.normalized
  rw [A.column] at he
  exact he

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace τ]
    [DiscreteMeasurableSpace τ] in
theorem real_projection (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (D : (κ → ℝ) →L[ℝ] τ → ℝ) :
    Pole.realMatrix (J := Separated.Quotient Z M) (Separated.residue hz)
      (realArray Z M D) = D := by
  refine matrix_ext fun i j => ?_
  rw [entry_apply]
  change (((realArray Z M D).map (Separated.residue hz)) *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  change Separated.residue hz (realArray Z M D i j) = _
  rw [realArray_entry,map_smul,map_one,smul_eq_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
