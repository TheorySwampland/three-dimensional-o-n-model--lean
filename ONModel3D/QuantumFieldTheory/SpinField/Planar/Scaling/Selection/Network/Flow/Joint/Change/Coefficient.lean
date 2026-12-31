module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Equation
import Mathlib.Tactic.NormNum

/-! The real part of the weighted marked recurrence is precisely
the measured radial channel on the invariant sector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Mobius.Table (Kit)
open Letter.Period Letter.Period.Magnetic.Germ
open Slot (Placement Room Local)
open Mark (Trace Linked panel gram)
open scoped Matrix Classical

variable {κ τ : Type} [Fintype κ] [Fintype τ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ] {r : ℕ}
    {F : Frame κ} {N N₀ : Tuning κ} {K : Kernel 2} {Δ : ℝ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] Stress.Insertion.Radial.Space (magneticExtension K) Δ}
    {g : Stress.Insertion.Radial.Space (magneticExtension K) Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ} {o : F.Tables}
    (a : Realization F N K Δ k f g D) (ha : D = Ring.inverse (g.comp f))
    (s : F.Solvable τ N₀ r o (Flow.reference K Δ k F.protect F.ratio.val))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t₀ : E →L[ℝ] E} {f₀ : (τ → ℝ) →L[ℝ] E} {g₀ : E →L[ℝ] τ → ℝ}
    {D₀ : (τ → ℝ) →L[ℝ] τ → ℝ}
    {P : (κ → ℝ) →L[ℝ] τ → ℝ} {S : (τ → ℝ) →L[ℝ] κ → ℝ}
    (hP : s.fold = Frame.array P) (hS : s.spread = Frame.array S)
    (h₀ : ∀ n, Channel.coefficient t₀ f₀ g₀ D₀ n =
      P.comp ((Channel.coefficient (radial K Δ F.ratio.val) f g D n).comp S))
    {u : Wide}

include a ha hP hS h₀

theorem rate_base (n : ℕ) (i j : τ) :
    (1/4:ℝ)^n * s.rates u (F.slice o u.width) (n,i,j) =
      entry i j (Channel.coefficient (F.ratio.val^3 • t₀) f₀ g₀ D₀ n) := by
  have hc : s.coefficients.form (Flow.reference K Δ k F.protect F.ratio.val) (n,i,j) =
      F.rung (n+1) * entry i j (Channel.coefficient t₀ f₀ g₀ D₀ n) := by
    rw [h₀,Frame.Solvable.coefficients,hP,hS]
    exact Frame.folded_form s.ladder rfl P S (Channel.coefficient (radial K Δ F.ratio.val) f g D)
      (a.rungs ha s.steady s.pairing) n i j
  rw [s.rates_base,s.coefficients.bounded_form rfl s.steady,hc,Channel.coefficient_smul,
    map_smul,smul_eq_mul,← mul_assoc,Frame.rung,← mul_assoc,← mul_pow,
    show (1/4:ℝ)*4 = 1 by norm_num,one_pow,one_mul,pow_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    {x : (ι → ℝ) → Table.Map F.Tone} (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o u.width)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0) (hp : F.Paid N₀ F.bound)

local notation "Q₀" => Separated.Quotient Z M

set_option maxHeartbeats 1100000 in
include h hx hx₀ hp in
theorem kernel_base {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {B : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (B y) = y} {O : Family} {U : Local F q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (hb : Linked (J := Separated.Quotient Z M) L p (panel (J := Separated.Quotient Z M) F L B hd) ((Trace.jet Z M).diagram o u x) U O φ) (n : ℕ) :
    let b := weightedPanel (R := Separated.Quotient Z M) (panel (J := Separated.Quotient Z M) F L B hd) (F.ratio.val^3)
    let Y := kernelMatrix b (realArray Z M P) (realArray Z M S) n
    LinearMap.toContinuousLinearMap (Y.map (Separated.residue hz)).mulVecLin =
      Channel.coefficient (F.ratio.val^3 • t₀) f₀ g₀ D₀ n := by
  intro b Y
  refine matrix_ext fun i j => ?_
  rw [entry_apply]
  change ((Y.map (Separated.residue hz)) *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  change Separated.residue hz (Y i j) = _
  have he : Y i j = _ := kernel_sample s h p S hx hx₀ Z M hp hb hP hS n i j
  rw [he,map_smul,smul_eq_mul,sample_zero,Function.comp_apply,Function.comp_apply,
    hx₀,Table.eval_apply]
  exact rate_base a ha s hP hS h₀ n i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
