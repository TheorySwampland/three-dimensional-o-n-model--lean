module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Recovery

/-! Reflection and separation pass to the limit of the fixed channel.
Each test uses only one finite collection of entries. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter MeasureTheory Reference Carrier Reflect Reflect.Readout
open Meet.Restart
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] {m : ℕ} {K : Channel (width m) A}
    {p : Letters A} {q : ℕ → Letters A} {β : Group3 →* Equiv.Perm A}

theorem expect_continuous {V : Finset Site} {f : (Site → A) → ℝ}
    (hf : Reads V f) : Continuous (fun u : Letters A => expect u f) := by
  obtain ⟨R,hR⟩ := (StatisticalMechanics.eventually_subset_box V).exists
  simp_rw [← (hf.table hR).gross_eq]
  unfold gross
  exact continuous_finsetSum _ fun x _ =>
    (continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_entries (A := A)) (box R)) x).mul continuous_const

theorem reflected_limit (hq : Tendsto q atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, Reflected (q n) β) : Reflected p β := by
  intro r l f hf hl hs
  apply le_of_tendsto_of_tendsto ((expect_continuous hf).continuousAt.tendsto.comp hq)
    (((expect_continuous (hf.mul (hf.shift (pole l)))).sqrt).continuousAt.tendsto.comp hq)
  exact hr.mono fun _ h => h hf hl hs

theorem separated_limit {d c J : ℝ} (hq : Tendsto q atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, Separated (q n) d c J) : Separated p d c J := by
  obtain ⟨n,hn⟩ := hr.exists
  refine ⟨hn.pos,hn.small,hn.gap,hn.power,?_⟩
  intro z r t V f g hf hg hV ht
  have hu : Continuous (fun u : Letters A => 2 * expect u f * expect u g + d^J) :=
    ((continuous_const.mul (expect_continuous hf)).mul (expect_continuous hg)).add continuous_const
  apply le_of_tendsto_of_tendsto ((expect_continuous (hf.mul hg)).continuousAt.tendsto.comp hq)
    (hu.continuousAt.tendsto.comp hq)
  exact hr.mono fun _ h => h.test hf hg hV ht

variable {U : Reader A} {G : Source} {w : Table A} {μ : FieldLaw 2}

omit [Nonempty A] in
theorem symmetric (h : Realization K U G w μ p) (hk : Tier.Respects β K)
    (hs : Tier.Symmetric β (U.sensor.draw μ)) : Tier.Symmetric β p := by
  intro a
  apply Tagged.Omit.invariant_limit (hk a) (hs a)
  intro S x
  exact (continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_entries (A := A)) S) x).continuousAt.tendsto.comp
    h.sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
