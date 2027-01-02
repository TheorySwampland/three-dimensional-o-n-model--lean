module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Minimum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample
import Mathlib.Tactic.Positivity

/-! One bound and one rapidly decreasing error work for every signed
argument in the window. The estimate is uniform in the test direction,
all retained degrees and all template words of the allowed length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Meet Network
open WordJet PowerSeries
open Selection.Path Selection.Path.Series
open Lag.Panel (compositionPrice composition_nonneg)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {k L : ℕ} {A E : ℝ}

open Meet.Weight (actual)
open Meet.Trajectory (layer)
open Meet.Resolvent (Sequence)
open Real (exp)
open Actual.Ancestor.Shift.Scale (Bounded Rapid constant)

variable {g : Filter ℕ} {w J : ℕ → ℝ}
    {p : Family ℕ X (Table.Map F.Tone)}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))}

theorem signed (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (hz : ∀ s, R s 0 = 0)
    (hp : BoundedCoeff g p) (hr : Respects g (actual w J) F p)
    {H : ℕ → ℕ} (hh : ShortRange g w H) (k L : ℕ) :
    ∃ U V : ℕ → ℝ, Bounded g w U ∧ Rapid g w V ∧
      ∀ᶠ s in g, 1 ≤ U s ∧ 0 ≤ V s ∧ ∀ t : ℤ, t.natAbs ≤ H s →
        Control F k L (U s) (V s) (Lag.Clock.signed R p t s) := by
  obtain ⟨D,hD,c,hc,h⟩ := controlled hp hr k L
  obtain ⟨B,hB,he⟩ := composition_price hR k
  let U := fun s => 1 + B * exp (H s)
  have hb : Bounded g w U := (constant hw zero_le_one).add ((constant hw hB).mul hh.bounded) hw
  refine ⟨fun s => U s * D,fun s => U s * (3 * exp (-c * minimum (actual w J) H s)),
    hb.mul (constant hw (zero_le_one.trans hD)),hb.times
      ((constant hw (by norm_num : (0:ℝ) ≤ 3)).times (hh.minimum_rapid hw hJ hu hn hc)),?_⟩
  filter_upwards [hh.move hw hJ h,he] with s hs ht
  have h₁ : 1 ≤ U s := le_add_of_nonneg_right (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le h₁ hD,
    mul_nonneg (zero_le_one.trans h₁) (by positivity),fun t htu => ?_⟩
  have hp' : ∀ i ≤ k, compositionPrice (Lag.Ordinary.argument R s t) i ≤ U s :=
    fun i hi => (ht t i hi).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Nat.cast_le.mpr htu)) hB).trans (le_add_of_nonneg_left zero_le_one))
  have hx := (Control.compose (hs t htu) (zero_le_one.trans hD) (by positivity)
    (Lag.Ordinary.argument_zero hz s t) hp')
  intro i hi x hx' v
  refine ⟨(hx i hi x hx' v).1,fun a ha => ((hx i hi x hx' v).2 a ha).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (minimum_le _ htu)) (neg_nonpos.mpr hc.le))) (by norm_num))
    (zero_le_one.trans h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
