module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Rows

/-! Recover the linear calibration from the very row returned by the
physical construction. All subvisits use that row and its original jet. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label

open Filter Module Reference Meet Meet.Reading Meet.Posterior Meet.Resolvent
open scoped Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {k : ℕ} {K : Channel k A} {D : Detector A X}
    {l g : Filter ℕ} {z : ℕ → ℤ → Letters A} {u : Letters A}
    {r : Row (Test.tests A) X} {b : Basis ι ℝ X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ}
    {S : ℕ → ℕ} {G : ∀ j, ℕ → X → Reverse.Row A (S j)}
    {n : ℕ → ℕ} {Q : Sample (Test.tests A) u}
    {Z₀ : ∀ s i, Sample (Test.tests A) (z s i)}
    {t : Base ℕ X (Test.Space A →L[ℝ] ℝ)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Test.Space A →L[ℝ] ℝ)))}

set_option maxHeartbeats 850000 in
theorem Exact.response [g.NeBot] (hx : Exact l n t R)
    (ha : Ray.Aligned g z b D p G) (e : Letter.Experiment K b D p u)
    (hF : Row.Returns g (measured_rows G) r)
    (ht : Layer.Word.Approach l n t Z₀ (r.forward (D.pull K)) (r.posterior Q.law) Q Q.law)
    (hr : Compare.Response l n t (Test.tests A).mass ((Test.tests A).cylinders.operator D) R) :
    ∀ L ≤ l, Compare.Response L n t (Test.tests A).mass ((Test.tests A).cylinders.operator D) R := by
  obtain ⟨r',hF',hd,hs,_⟩ := ha.stationary e (directions X)
  have he : first r.terms = first r'.terms := tendsto_nhds_unique hF.linear hF'.linear
  have h₁ (x : X) : (Test.tests A).cylinders.operator D (first r.terms x) = x := by
    rw [he]
    change first (r'.forward D) x = x
    rw [hd,first_apply,FormalMultilinearSeries.id_apply_one]
  have h₂ (x : X) : first (r.forward (D.pull K)) x = x := by
    rw [Row.forward_first,he,← Row.forward_first]
    exact hs x
  have hu := Row.equilibrium Q r D (D.pull K) h₁ h₂
  obtain ⟨δ,hδ,hclose⟩ := ht.linear
  intro L hL
  exact hx.subfilter hr hu.split hu.positive ht.mass hu.contraction hu.detects
    hδ hclose ht.bound ht.forward ht.posterior hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label
