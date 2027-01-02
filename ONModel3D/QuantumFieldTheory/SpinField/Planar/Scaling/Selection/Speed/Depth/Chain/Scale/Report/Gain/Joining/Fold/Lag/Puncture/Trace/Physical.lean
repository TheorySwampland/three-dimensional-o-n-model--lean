module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Physical
import Mathlib.Tactic.Ring

/-! For the actual measured spin law, use the first moment in the starting free box in the one-charge remainder estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset MeasureTheory NonGaussian Stress.Fixed TreeJet
open StatisticalMechanics PhaseDiagram
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L r d : ℕ} {S : Finset Site} {z : Site} {ν : State}
    {D E : Set Site} {P : Sensor A 0 L} {V : Kernel (↥S → A) I}
    {T : Kernel (↥S → A) J} {Q : Model (↥S → A)}
    {e : Group3 → Equiv.Perm I} {β : Group3 →* Equiv.Perm A}

open Stress.Fixed.Construction
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Single (price)
open Wedge (projection paired colors sum_prediction)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {M N α : ℝ}

set_option maxHeartbeats 1200000 in
theorem physical (hν : IsFreeBoundaryState betaChi ν)
    (hU : Single.Uniform ν α N) (hm : Forward ν M) (hq : Measured P ν Q)
    (hr : 1 ≤ r) (hd : r ≤ d)
    (hv : V.Uses D) (ht : T.Uses E) (hde : Disjoint D E)
    (hi : V.Housed P z r)
    (he : ∀ o, DependsOn (T.obs P o) (StatisticalMechanics.move z (box d) : Set Site)ᶜ)
    (ho : ∀ o, 0 < Q.charge T o)
    (hp : Covariant β (reader P))
    (hc : ∀ a : Group3, a.1 = 1 → Expense.Commutes V (Expense.flip (β a) ↥S) (e a)) :
    Mode Q T V (V.reference P z r r) e (projection ν Q P T z) (M*N*price ν α r d) := by
  intro X hx L₀ hL hX
  have hb (i : Fin 2) := V.shifted_bounded P z (X i)
  have hw (i : Fin 2) : prediction (V.shifted P z (X i)) r ≤ L₀ := by
    refine (prediction_le_integral hr (hb i).1 ((hb i).integrable _)).trans ?_
    refine le_trans ?_ (hX i)
    rw [Scalar.Charge.absMean,Kernel.reference_mean]
    exact integral_mono ((hb i).integrable _).abs
      ((V.shifted_bounded P z _).integrable _) (V.shifted_abs P z (X i))
  obtain ⟨b,hb'⟩ := hU r hr L₀ hL _ (colors hp hc hx z) hb (fun i => hi (X i)) hw
  refine ⟨b,fun i => ?_⟩
  have ha := (hb' d hd).2 i
  have hs : DependsOn (V.shifted P z (X i) - b • Single.spin i) (box d : Set Site) := by
    refine fun _ _ h => congrArg₂ (· - ·) (hi (X i) ?_) (congrArg (b • ·)
      ((Single.spin_local d).support i h))
    exact fun t ht' => h t (Critical.Cut.box_subset hd ht')
  have hb'' : IsBoundedObservable (V.shifted P z (X i) - b • Single.spin i) :=
    (hb i).sub ((coordinate_bounded 0 i).smul _)
  have ht' (o : J) : IsBoundedObservable (T.obs P o) :=
    ⟨(T.obs_test P o).1,1,(T.obs_test P o).2⟩
  simp_rw [paired hq hv ht hde ho]
  refine (sum_prediction hν hm (hr.trans hd) hb'' hs ht' (T.obs_nonneg P)
    (T.obs_total P) he).trans ?_
  exact (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hm.1)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
