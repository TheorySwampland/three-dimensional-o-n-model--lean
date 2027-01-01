module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Widen

/-! The observed stamp on the wider branch reads the very same inverse Gram map at each physical parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} [Fintype τ] {g : τ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l₀ : Filter I} {w : I → Fin r → ℝ}
    {P₀ : I → FieldLaw 2} {G : I → Reference.Source}
    {p₀ : Seminorm ℝ (SpinTest 2)} {C : ℝ}

local notation "R" => MvPowerSeries (Fin r) ℝ

variable [l₀.NeBot]

theorem observed (hw : η.val ≤ μ.val) (hμ : μ.val ≤ 1/10)
    {ν : Collision.State} (h : Supply.Gap σ Q Δ d) (hd : 3 ≤ d) (hδ : Δ+2*σ ≤ 3)
    (ha : Sample ν (normalizedKernel Q)) (hf : Fusion.Odd.Full (normalizedKernel Q) Δ)
    (hk : 0 < k) (hQ : Spherical.Base (normalizedLaw Q))
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto w l₀ (𝓝 0))
    (he : ∀ᶠ i in l₀, (fun j => g j (w i)) = 0)
    (hP : ∀ᶠ i in l₀, Reference.Generates (G i) (P₀ i))
    (hW : ∀ᶠ i in l₀, Spherical.Physical Q p₀ C (G i) (P₀ i) (V.kernel (w i)) (V.exponent (w i)))
    (ho : ∀ᶠ i in l₀, OrthogonalLaw (P₀ i))
    (hh : Spherical.Heights l₀ (V.kernel ∘ w) (V.exponent ∘ w) Q Δ)
    {Y : Flow.Family → R} {D : Module.End R (κ → R)}
    (hD : ∀ v, Mark.gram t.frame W.form (D v) = v)
    (hp : t.book.Printed W.form D t.frame Y)
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = t.frame.slice t.gain.sheet η.width)
    (hr : ∀ i, Grade.Realizes a.drift (scaled t.frame (t.gain.raised Y) η.val i)
      (fun v => x v i)) :
    let X₀ := X.atWidth μ hμ
    let y₀ := X.F.widen η.val μ.val ∘ (J.move ∘ x)
    ∀ᶠ i in l₀, Nonempty (Reading t X₀ h k (y₀ (w i)) η (x (w i))
      (P₀ i) (V.kernel (w i)) (V.exponent (w i))) := by
  intro X₀ y₀
  obtain ⟨hc,hs,ht⟩ := High.Leading.physical V sp hQ hi hg hz he hP hW ho hh
  have hu := hx.continuousAt.tendsto.comp hz
  rw [h₀] at hu
  have hj := J.real_widen t.result.solution.steady hw hμ sp h hd hδ ha hf hk hc hs ht ho hu
    (V.exponent_limit hz) t.invariant t.book_ends
  filter_upwards [hj,printed t V hi hg hz he hs hD hp hx hr,hs,ho] with i hj' hp' hs' ho'
  obtain ⟨U,hU,hp''⟩ := hp'
  obtain ⟨e₀,hb,hL,hU',ho₀⟩ := hj' U hU hp''
  refine ⟨⟨e₀,hs',ho',hb,hL,?_,?_,ho₀⟩⟩
  · rw [hU']
    exact hU
  rw [hU']
  exact hp''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
