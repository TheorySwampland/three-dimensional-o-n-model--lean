module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Box

/-! A fixed finite magnetic reader with a positive tolerance.
For every odd block update it suffices to compare one-site
probabilities against that same reader at the final width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {U : Reader A} {δ d : ℝ}

def Matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (μ : FieldLaw 2) (c : Spacing)
    (hc : Mixing.Interior K) (hU : Tight U) (d : ℝ) : Prop :=
  ∀ j : ℕ, 17 ≤ j → ∀ᶠ n in atTop, ∀ᶠ L in joint hν S p μ c,
    let M := Tree.combine (Tree.extent r n) L
    (Tree.iterate (Terminal.rule hc) (sensor hU hS (boxUnit hν) L) n).output.Close
      (sensor hU hS (boxUnit hν) M) (domain j) d

theorem Stable.passes {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {c : Spacing} {hc : Mixing.Interior K} {hU : Tight U}
    (hs : Stable hν hS hU d δ) (hm : Matched hν hS p μ c hc hU d) :
    ∀ j : ℕ, 17 ≤ j → ∀ᶠ n in atTop, ∀ᶠ L in joint hν S p μ c,
      (Tree.iterate (Terminal.rule hc) (sensor hU hS (boxUnit hν) L) n).output.Small
        j (domain j) δ := by
  intro j hj
  filter_upwards [hm j hj] with n hn
  have ht : Tendsto (Tree.combine (Tree.extent r n)) (joint hν S p μ c) atTop := by
    refine (tendsto_atTop_mono ?_ tendsto_id).mono_left (inf_le_left.trans inf_le_left)
    intro L
    exact Nat.le_add_left _ _
  filter_upwards [ht.eventually hs,hn] with L hl h
  exact hl j (by omega) _ h

theorem matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hA : Ramp.Shell.Average ν) :
    ∃ (c : Spacing) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (U : Reader A) (hU : Tight U) (d : ℝ),
      (joint hν S p μ c).NeBot ∧ Regular U ∧ 0 < d ∧
      ∀ {r : ℕ} {K : Channel (width r) A} {T : Table A} (hc : Mixing.Interior K),
        (∀ V x, Tendsto (fun n => entries
          (K.push^[n] (U.sensor.draw (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) →
        Matched hν hS p μ c hc hU d →
        ∃ (q : Letters A) (hq : Stationary K T q) (e : Estimates hq.fixed), ∀ m : ℕ,
          let P := e.prediction m
          ‖P.posterior.comp (Coupling.remove P.tests.mass P.average)‖ < 1 := by
  obtain ⟨δ,c,hδ,hc',h⟩ := box_prediction hν hS hp hμ hΔ
  obtain ⟨A,fa,ma,sa,U,hU,d,hu,hd,hs⟩ := stable hν hS hA hδ
  have hne : Nonempty A := (U.law 0).nonempty
  refine ⟨c,A,fa,ma,sa,hne,U,hU,d,hc',hu,hd,?_⟩
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  intro r K T hc he hm
  exact h hc hU hu he (hs.passes hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
