module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local prediction for two tables on one spin sample. The number of
bands precedes the bound K of the profiles, then come the number of
height cells, the precision and the resolution of the rows. The number
of rows in both tables is arbitrary. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter.Window (Near)
open Recovery.Letter.White (signal continuous_signal)
open Block (width)
open scoped ENNReal Topology Classical

theorem doubleAmp_measurable {I₀ I₁ I₂ : Type} (X m : ℝ) (h : I₂ → Near × I₀) (a : I₁ → ℝ)
    (κ : I₂ → ℝ) (i : I₁ ⊕ I₂) :
    Measurable fun e : Near → I₀ → unitInterval => doubleAmp X m h a κ e i := by
  rcases i with i | j
  · exact measurable_const
  · have he : Measurable fun e : Near → I₀ → unitInterval => (e (h j).1 (h j).2 : ℝ) :=
      measurable_subtypeVal.comp ((measurable_pi_apply (h j).2).comp (measurable_pi_apply (h j).1))
    exact ((((he.const_add 1).const_mul m).const_mul (κ j)).div_const X).sqrt

theorem signal_joint {E I : Type} [MeasurableSpace E] (C : I → Finset Site) {w : E → I → ℝ}
    (hw : ∀ i, Measurable fun e => w e i) (u : I × Fin 2) :
    Measurable fun p : E × SpinConfiguration 2 => signal C (w p.1) u p.2 := by
  refine measurable_const.mul (Finset.measurable_sum _ fun x _ => ((hw u.1).comp measurable_fst).mul ?_)
  have h := (Pulse.continuous_pointReading (fun _ : Unit => x) (fun _ => 1) ((),u.2)).measurable
  have he : (fun p : E × SpinConfiguration 2 => (p.2 x).val u.2) =
      (Pulse.pointReading (fun _ : Unit => x) (fun _ => 1) ((),u.2)) ∘ Prod.snd :=
    funext fun p => (one_mul _).symm
  exact he ▸ h.comp measurable_snd

theorem double_trial {ν : Mesh.Grid.Law} {η B : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hB : 0 < B)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r) (hA : Ramp.Shell.Average ν)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ n : ℕ, 0 < n ∧ ∀ K : ℝ, 1 ≤ K → ∀ (I₀ : Type) [Fintype I₀], ∀ᶠ m : ℝ in atTop,
      ∃ d > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] {c v : Site}
        {C : Near × I₀ → Finset Site} {tag : Near × I₀ → Bool} {D₁ : I₁ → Finset Site}
        {t : I₁ → Bool} {D₂ : I₂ → Finset Site} {h : I₂ → Near × I₀} {a : I₁ → ℝ} {κ : I₂ → ℝ},
        Double n d K m c L v C tag D₁ t D₂ h a κ → ∀ J ∈ Block.pinsets v,
        (∫ e, Block.meanGap c L
            (signal (Sum.elim D₁ D₂) (doubleAmp (boxSum ν (width L)) m h a κ e))
            (fun u => (continuous_signal _ _ u).measurable) v J
          ∂Measure.pi fun _ : Near => (volume : Measure (I₀ → unitInterval))) ≤ ξ := by
  obtain ⟨n,ε,hn,hε,hmean⟩ := loaded_mean hA hξ
  refine ⟨n,hn,fun K hK I₀ _ => ?_⟩
  filter_upwards [hmean K hK I₀,eventually_ge_atTop 1] with m hm hm₁
  have hK₀ := zero_lt_one.trans_le hK
  have hm₀ := zero_lt_one.trans_le hm₁
  obtain ⟨d,hd,hest⟩ := layered_estimate hν ht hη hB hg (show 0 < 2*K*m by positivity) hε
  refine ⟨d,hd,?_⟩
  filter_upwards [hm,hest] with L hL he
  intro I₁ I₂ _ _ c v C tag D₁ t D₂ h a κ H J hJ
  refine hL hJ H.heights (H.factor_mem hK) (H.first_mem (by positivity)) _ ?_ fun e => ?_
  · exact Block.meanGap_test c L v J (S := fun e : Near → I₀ → unitInterval =>
      signal (Sum.elim D₁ D₂) (doubleAmp (boxSum ν (width L)) m h a κ e))
        (signal_joint _ (doubleAmp_measurable _ _ _ _ _))
  · exact he (H.layered hν hK hm₁ e) J hJ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
