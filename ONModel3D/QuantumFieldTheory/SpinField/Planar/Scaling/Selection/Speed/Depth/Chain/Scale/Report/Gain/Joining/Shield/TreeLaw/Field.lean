module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Finer

/-! At the real base point freeze a single magnetic sample. The
remaining randomness is exactly the finite private tree with
constant sensor rows and the unmodified channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

open Critical
open Experiment.Reading (regroup)
open Recovery.Layer.Band.Tree (child)

variable (P₁ : Reference.Sensor (Field 2) B) (L : Experiment.Layout m)

def fixedRows (H : Word B m → Law B) (ω : Field 2) : Experiment.Rows L B where
  sensor z d _ := P₁.read ω (child m z.val d)
  measurable _ _ _ := measurable_const
  rule _ _ := H

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem fixed_channel (H : Word B m → Law B) (ω : Field 2) :
    channel H (fixedRows P₁ L H ω) = fun _ => H := by
  funext z
  rcases z with ⟨⟨_|i,v⟩,hz⟩ <;> rfl

theorem fixed_value (t : Balance.Track B ρ J b G)
    (μ : ProbabilityMeasure (Field 2)) (f : (L.Index → B) → ℝ) :
    value (L := L) (entries ((regroup P₁ m).draw μ) L.leaf)
      (fun _ => ρ.kernel) f =
      ∫ ω, (((fixedRows P₁ L ρ.kernel ω).book t).law (Cut.neutral L)).mean (f ∘ extract b)
        ∂μ.toMeasure := by
  rw [sensor_value]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [project]
  simp_rw [prices,fixed_channel]
  rfl

theorem signal_measurable (hl : L.Separate) (t : Balance.Track B ρ J b G)
    (i : L.Index) (y : B) :
    Measurable fun ω => (Cut.signal (fixedRows P₁ L ρ.kernel ω) ρ.kernel (Cut.neutral L) i).mass y := by
  let g := fun z : L.Index → B => if z i = y then (1:ℝ) else 0
  have he (ω : Field 2) :
      (Cut.signal (fixedRows P₁ L ρ.kernel ω) ρ.kernel (Cut.neutral L) i).mass y =
      ∑ z : L.Index → B, (Law.array (fun v : ↥L.leaf =>
        (regroup P₁ m).read ω v.val)).mass (root z) *
          term (fun _ => ρ.kernel) z * g z := by
    have hr := Cut.signal_mean hl t (fixedRows P₁ L ρ.kernel ω) (Cut.neutral L) i
      (fun x => if x = y then 1 else 0)
    have hh := project t (fixedRows P₁ L ρ.kernel ω) (Cut.neutral L) g
    simp_rw [prices,fixed_channel] at hh
    refine Eq.trans ?_ hh
    simpa only [g,Function.comp_apply,Law.mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hr.symm
  simp_rw [he]
  exact Finset.measurable_fun_sum univ fun z _ =>
    ((Finset.measurable_fun_prod _ (fun v _ =>
      (regroup P₁ m).measurable v.val (root z v))).mul_const _).mul_const _

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
