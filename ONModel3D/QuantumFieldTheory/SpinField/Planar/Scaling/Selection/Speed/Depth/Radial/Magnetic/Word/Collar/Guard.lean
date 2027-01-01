module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Ready

/-! Use only the visits made in the given time interval. A single choice covers masked and unmasked versions of the interior report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


open MeasureTheory NonGaussian StatisticalMechanics WordJet
open Recovery.Layer.Band.Tree (power word pair word_measurable)
open Meet.Separation (remote measurable_remote)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Cross (extended_mix later)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

def Guard (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε C c : ℝ) :=
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {m : ℕ} {K : Reference.Channel (width m) A} (hi : Meet.Mixing.Interior K)
    (q : Letters A) (t p n H N : ℕ), p ≤ n → ∀ (hn : n ≤ H) (hH : H ≤ N),
    Recovery.Layer.Band.Tree.Visits ν q.toMeasure id (power (Meet.Terminal.rule hi) t) n ε →
    ∀ P : Site → Word A (extent m t) → Law A,
    (∀ i, i ∉ box p → power (Meet.Terminal.rule hi) t i = P i) →
      Paid P q hH p hn (charge C c p n)

theorem guard (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ ε ≤ δ, Guard ν ε C c := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := Ring.separated hν ht
  refine ⟨δ,hδ,C,hC,c,hc,?_⟩
  intro ε hε A _ _ _ _ m K hi q t p n L N hp hn hL hv P he
  let k := combine p (extent m t)
  have hb : Stress.Fixed.Gap.Report.error (pair P q.toMeasure) (word k Prod.fst)
      (remote (extent m t) n N) (word n Prod.snd) ≤ C*(1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-p))) :=
    h le_rfl hp (hn.trans hL) (Meet.Separation.relax hv hε) he
  exact extended_mix (later P hn hL) (pair P q.toMeasure) (word_measurable k measurable_fst)
    (measurable_remote _ _ _) (word_measurable n measurable_snd) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
