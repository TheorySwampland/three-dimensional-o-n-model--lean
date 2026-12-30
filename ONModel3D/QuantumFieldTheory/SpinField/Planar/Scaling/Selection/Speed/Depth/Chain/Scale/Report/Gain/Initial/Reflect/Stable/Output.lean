module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stable.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! A fixed channel applied any positive number of times carries every bounded local mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory ProbabilityTheory Reference Carrier
open Recovery.Layer.Band
open Recovery.Letter (Word Sensor)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p q : Letters A} {M ℓ ℓ' : ℕ} {T : Site → Word A M → Law A}

theorem Carries.output (h : Tree.Output T p.toMeasure q.toMeasure) : Carries T p q := by
  intro V f hf
  have hm := Spin.word_measurable hf.support
  have hi : Integrable (fun e : (Site → A) × (Site → A) => f e.2) (Tree.pair T p.toMeasure) :=
    (integrable_const (1:ℝ)).mono' (hm.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun e => (Real.norm_eq_abs _).trans_le
        ((abs_of_nonneg (hf.pos e.2)).trans_le (hf.unit e.2)))
  unfold expect
  rw [← h.eq,integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact (Measure.integral_compProd (μ := p.toMeasure) (κ := Tree.channel T)
    (f := fun e : (Site → A) × (Site → A) => f e.2) hi).symm

theorem Carries.stationary {K : Channel (width M) A} (hk : Meet.Mixing.Interior K)
    (hp : K.push p = p) (k : ℕ) : Carries (Tree.power (Meet.Terminal.rule hk) k) p p :=
  Carries.output ((Meet.Terminal.output hk hp).iterate k)

theorem Carries.actual {ν : ProbabilityMeasure Ω}
    {P : Sensor A 0 ℓ} {Q : Sensor A 0 ℓ'} {κ δ κ' δ' : ℝ}
    (he : Q.read = (Tree.one P M T).output.read) (hp : Reported ν p P κ δ)
    (hq : Reported ν q Q κ' δ') : Carries T p q :=
  fun hf => Lift.expected T hf he hp hq

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem power_floor {K : Channel (width M) A} (hk : Meet.Mixing.Interior K)
    {u : ℝ} (h : ∀ y a, u ≤ (K.rule y).mass a) (k : ℕ) :
    ∀ i y a, u ≤ (Tree.power (Meet.Terminal.rule hk) k i y).mass a :=
  Tree.power_lower _ (fun _ _ _ => h _ _) k

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
