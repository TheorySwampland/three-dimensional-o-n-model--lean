module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Book

/-! Real observations at each point of an arc use the same book,
law and dual as the printed slice. Both compression rules are
available for arbitrarily many steps on a common neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Transport

open Network Network.Flow Filter
open Network.Eliminate (low)
open Critical.Interaction (Kernel OrthogonalLaw UnitTwoPoint)
open Spherical (Data Arbitrary)
open Network.Flow.Grade (law)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Diagram (Graph)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Stress.Fusion.Odd (Full)
open scoped Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {X : Supply κ Q Δ p d u η}
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {z : Realization F N (normalizedKernel Q) Δ k f g D}
    {bound : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)}
    {t : Network.Flow.Grade.Gain F (baseline F.period z.sound F.cost_pos bound)}
    (J : Transport z bound t X)

theorem real_along {I : Type*} {l : Filter I} [l.NeBot] {K : I → Kernel 2}
    {δ : I → ℝ} {P : I → FieldLaw 2} {x : I → Table.Map F.Tone}
    {ν : Collision.State} {a : ℕ} (s : Spectrum Q Δ) (h : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hp : Δ+2*σ ≤ 3)
    (ha : Sample ν (normalizedKernel Q)) (hf : Full (normalizedKernel Q) Δ)
    (hk : 0 < a) (hc : Arbitrary l K δ Q Δ) (hs : ∀ᶠ i in l, Spherical.Data (P i) (K i) (δ i))
    (ht : ∀ᶠ i in l, UnitTwoPoint (K i) (δ i)) (ho : ∀ᶠ i in l, OrthogonalLaw (P i))
    (hx : Tendsto x l (𝓝 (F.slice t.sheet η.width))) (hδ : Tendsto δ l (𝓝 Δ))
    {b : Mark.Book κ} (hb : Mark.Orbit.Invariant b ℝ) (he : F.ends = b.ends) :
    ∀ᶠ i in l, ∀ U : Module.End ℝ (κ → ℝ),
      (∀ y, Mark.gram F (Network.Flow.Grade.law (K i) (δ i)) (U y) = y) →
      b.Printed (Network.Flow.Grade.law (K i) (δ i)) U F (t.actual η (x i)) →
      ∃ w : Interpret.Stamp X.h X.m.a X.o (J.move (x i)), w.b = b ∧
        w.L = Network.Flow.Grade.law (K i) (δ i) ∧ w.D = U ∧ X.Observed h a (J.move (x i)) w := by
  have hv := (J.move.continuous.tendsto _).comp hx
  rw [J.initial] at hv
  filter_upwards [X.observed_along s h hd hp ha hf hk hc hs ht hv hδ,hs,ho]
    with i hi h₁ h₂ U hU hx
  obtain ⟨w,hb',hl,hd',hw⟩ := J.stamp_law h₁ h₂ hb he hU hx
  exact ⟨w,hb',hl,hd',hi w hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Transport
end
