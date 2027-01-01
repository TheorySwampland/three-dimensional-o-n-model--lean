module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Widen

/-! Interpret a single real analytic chart on the survey locus,
including its precise table and dual at every larger width. -/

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

variable {θ : Wide} {V : Flow.Family → ℝ}

open Critical QFTInfra.Foundation Stress
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Equator.Rigid (normalizedLaw)
open UniqueCFT.Rigidity.Arc (complexSeries)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {W : Short.Free.Fields a α}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (y : Network.Flow.Grade.Survey W o₀ η₀)
    {τ : Type} [Fintype τ] {G₀ : τ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} [l.NeBot] {w : I → Fin r → ℝ}
    {P : I → FieldLaw 2} {G : I → Reference.Source} {q : Seminorm ℝ (SpinTest 2)} {C : ℝ}

set_option maxHeartbeats 1100000 in
theorem survey (hV : Steady F.cost F.period_pos
    (baseline F.period z.sound F.cost_pos bound) V)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
    {ν : Collision.State} {j : ℕ} (sp : Spectrum Q Δ) (h : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hp : Δ+2*σ ≤ 3)
    (ha : Sample ν (normalizedKernel Q)) (hf : Full (normalizedKernel Q) Δ)
    (hk : 0 < j) (hQ : Spherical.Base (normalizedLaw Q))
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) G₀)
    (hg : ∀ i, AnalyticAt ℝ (G₀ i) 0) (hz : Tendsto w l (𝓝 0))
    (he : ∀ᶠ i in l, (fun j => G₀ j (w i)) = 0)
    (hP : ∀ᶠ i in l, Reference.Generates (G i) (P i))
    (hW : ∀ᶠ i in l, Spherical.Physical Q q C (G i) (P i) (y.kernel (w i)) (y.exponent (w i)))
    (ho : ∀ᶠ i in l, OrthogonalLaw (P i))
    (hh : Spherical.Heights l (y.kernel ∘ w) (y.exponent ∘ w) Q Δ)
    {b : Mark.Book κ} (hb : Mark.Orbit.Invariant b ℝ) (hF : F.ends = b.ends)
    {x : (Fin r → ℝ) → Table.Map F.Tone} (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = F.slice t.sheet η.width)
    {U : I → Module.End ℝ (κ → ℝ)}
    (hU : ∀ᶠ i in l, let L := Network.Flow.Grade.law (y.kernel (w i)) (y.exponent (w i))
      (∀ c, Mark.gram F L (U i c) = c) ∧ b.Printed L (U i) F (t.actual η (x (w i)))) :
    let Y := X.atWidth θ hθ
    let x' := fun z => X.F.widen η.val θ.val (J.move (x z))
    AnalyticAt ℝ x' 0 ∧ x' 0 = Y.base ∧
    ∀ᶠ i in l, ∃ e : Interpret.Stamp Y.h Y.m.a Y.o (x' (w i)), e.b = b ∧
      e.L = Network.Flow.Grade.law (y.kernel (w i)) (y.exponent (w i)) ∧
      e.D = U i ∧ Y.Observed h j (x' (w i)) e := by
  intro Y x'
  obtain ⟨hc,hs,ht⟩ := Leading.physical y sp hQ hi hg hz he hP hW ho hh
  have hu := hx.continuousAt.tendsto.comp hz
  rw [h₀] at hu
  refine ⟨((X.F.widen η.val θ.val).analyticAt _).comp ((J.move.analyticAt _).comp hx),?_,?_⟩
  · dsimp only [x']
    rw [h₀,J.initial,X.F.slice_widen X.stable η θ hw]
    rfl
  filter_upwards [J.real_widen hV hw hθ sp h hd hp ha hf hk hc hs ht ho hu
    (y.exponent_limit hz) hb hF,hU] with i h₁ h₂
  exact h₁ _ h₂.1 h₂.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Transport
end
