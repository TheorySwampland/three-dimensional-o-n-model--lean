module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample

/-! Retain the sampled exponent, table, inverse, field law and kernel on one real arc. -/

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

open scoped Ring

variable {σ : ℝ} {k : ℕ} {h : Supply.Gap σ Q Δ d}
    {x : ℝ → Table.Map t.frame.Tone} {curve : ℝ → Table.Map X.F.Tone}
    {δ : ℝ → ℝ}

theorem sample (h₀ : x 0 = t.frame.slice t.gain.sheet η.width) (hx : AnalyticAt ℝ x 0)
    (hc : curve 0 = X.base) (ha : AnalyticAt ℝ curve 0)
    (hd : δ 0 = Δ) (hδ : AnalyticAt ℝ δ 0) :
    let D := inverse X ∘ curve
    AnalyticAt ℝ D 0 ∧ ∃ C > (0:ℝ), ∃ A > (0:ℝ),
    ∀ (I : Type*) (l₀ : Filter I) (w : I → ℝ) (ν : I → FieldLaw 2) (K : I → Kernel 2),
      Tendsto w l₀ (𝓝[≠] 0) →
      (∀ᶠ i in l₀, Nonempty (Reading t X h k (curve (w i)) η (x (w i)) (ν i) (K i) (δ (w i)))) →
      ∀ᶠ i in l₀, ∃ p : Grade.Sample t.gain t.book η C A Δ,
        p.δ = δ (w i) ∧ p.x = x (w i) ∧ p.D = (D (w i)).toLinearMap ∧
        p.Q = ν i ∧ p.K = K i := by
  intro D
  have ht := hx.continuousAt.tendsto
  rw [h₀] at ht
  obtain ⟨C,hC,hpaid⟩ := t.gain.uniform ht
  refine ⟨(analytic_inverse X).comp_of_eq ha hc,C,hC,‖inverse X X.base‖+1,by positivity,?_⟩
  intro I l₀ w ν K hw hread
  have hw₀ := hw.mono_right nhdsWithin_le_nhds
  have hb := ha.continuousAt.tendsto.comp hw₀
  have hv := hδ.continuousAt.tendsto.comp hw₀
  rw [hc] at hb
  rw [hd] at hv
  filter_upwards [hw₀.eventually hpaid,hb.eventually (inverse_bound X),hread,
    hv.eventually_const_le (sub_lt_self Δ zero_lt_one),
    hv.eventually_le_const (lt_add_one Δ)] with i h₁ h₂ h₃ h₄ h₅
  obtain ⟨e₀⟩ := h₃
  have he : e₀.stamp.D = (D (w i)).toLinearMap :=
    LinearMap.ext fun y => (e₀.observed.chain.dual y).symm
  refine ⟨⟨ν i,K i,δ (w i),e₀.data,⟨h₄,h₅⟩,e₀.stamp.D,e₀.dual,?_,x (w i),
    e₀.printed,h₁⟩,rfl,rfl,he,rfl,rfl⟩
  rw [he]
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
