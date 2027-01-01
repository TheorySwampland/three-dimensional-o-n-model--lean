module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Charges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction
import Mathlib.Tactic.Ring

/-! The common mode is the prediction of the central spin itself. The input may be any signed two-color function of a finite private report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset MeasureTheory NonGaussian Stress.Fixed TreeJet
open StatisticalMechanics PhaseDiagram
open Recovery.Layer.Match (Colors toggle toggle_apply exchange)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant turn color color_apply)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L r d : ℕ} {S : Finset Site} {z : Site} {ν : State}
    {D E : Set Site} {P : Sensor A 0 L} {V : Kernel (↥S → A) I}
    {T : Kernel (↥S → A) J} {Q : Model (↥S → A)}
    {e : Group3 → Equiv.Perm I} {β : Group3 →* Equiv.Perm A}
    {X : Fin 2 → I → ℝ}

open Stress.Fixed.Construction
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Single (price)
open TreeJet.Replace (relocate)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {M N α : ℝ}

def projection (ν : State) (Q : Model (↥S → A)) (P : Sensor A 0 L)
    (T : Kernel (↥S → A) J) (z : Site) (i : Fin 2) (o : J) : ℝ :=
  (∫ σ, relocate z (Single.spin i) σ * T.obs P o σ ∂ν.toMeasure) / Q.charge T o

theorem paired (hq : Measured P ν Q)
    (hv : V.Uses D) (ht : T.Uses E) (hd : Disjoint D E)
    (ho : ∀ o, 0 < Q.charge T o) (z : Site) (i : Fin 2) (f : I → ℝ) (b : ℝ) (o : J) :
    Q.charge T o * |Q.average T V f o - projection ν Q P T z i o * b| =
      |∫ σ, relocate z (V.shifted P z f - b • Single.spin i) σ * T.obs P o σ ∂ν.toMeasure| := by
  have he (σ : Ω) : StatisticalMechanics.shift (-z) (StatisticalMechanics.shift z σ) = σ := by
    funext p
    change σ (z + (-z + p)) = σ p
    rw [add_neg_cancel_left]
  have ht' : IsBoundedObservable (T.obs P o) := ⟨(T.obs_test P o).1,1,(T.obs_test P o).2⟩
  have ha := ht'.mul (Expense.original_bounded P V f)
  have hb : IsBoundedObservable (fun σ => relocate z (Single.spin i) σ * T.obs P o σ) :=
    ((coordinate_bounded 0 i).translate z).mul ht'
  have hh (σ : Ω) : relocate z (V.shifted P z f - b • Single.spin i) σ * T.obs P o σ =
      T.obs P o σ * V.value P f σ - (relocate z (Single.spin i) σ * T.obs P o σ)*b := by
    simp only [relocate,Kernel.shifted,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,he]
    ring
  simp_rw [hh]
  rw [integral_sub (ha.integrable ν) ((hb.integrable ν).mul_const b),integral_mul_const,
    Thick.joint P Q hq ht hv hd.symm ho f o,← abs_of_pos (ho o),← abs_mul,mul_sub,
    ← mul_assoc,projection,mul_div_cancel₀ _ (ho o).ne',abs_of_pos (ho o)]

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
    Mode Q T V e (projection ν Q P T z) (M*N*price ν α r d) := by
  intro X hx L₀ hL hX
  have hb (i : Fin 2) := V.shifted_bounded P z (X i)
  have hw (i : Fin 2) : prediction (V.shifted P z (X i)) r ≤ L₀ :=
    Single.prediction_bounded hr (hb i) fun _ => V.value_le P (hX i) _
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
  change (∑ o, Q.charge T o * |Q.average T V (X i) o - projection ν Q P T z i o * b|) ≤ _
  simp_rw [paired hq hv ht hde ho]
  refine (sum_prediction hν hm (hr.trans hd) hb'' hs ht' (T.obs_nonneg P)
    (T.obs_total P) he).trans ?_
  exact (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hm.1)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
