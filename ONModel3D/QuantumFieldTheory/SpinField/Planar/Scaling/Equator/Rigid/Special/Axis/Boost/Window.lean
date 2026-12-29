module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimeMoment

/-! Intertwining the spacetime phase identifies the cut properties of
each compact real window with its own positive-energy integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open MeasureTheory NonzeroQFT Vacuum Margin
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T q C : ℝ} {σ : Measure EnergyPoint} {τ : Measure ℝ} {f : ℝ → ℝ}

def Transports (G : Ground E) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) : Prop :=
  ∀ (w : Event → ℝ) (u : Lp ℂ 2 σ),
    (⇑u =ᵐ[σ] fun z => ∫ p, (w p:ℂ) * wave (Turn.origin p z)) →
    ∀ t θ s : ℝ, ∃ v : Lp ℂ 2 σ,
      (⇑v =ᵐ[σ] fun z => ∫ p, (w p:ℂ) * wave (Turn.phase θ t s p z)) ∧
      boostAt G.vacuum (G.net.alg (wedge t 0 θ)) (Real.exp s) (J u) = J v

theorem window [SigmaFinite σ] (K : Kinematics G) (H : Shift G)
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} (hB : Transports G J)
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (n : ℕ)
    (hT : 0 < T) (hl : smearedVector J f n ∈ network G (cone (vertical T))) :
    Constants (network G) (smearedVector J f n) ∧
      Supports (network G) (smearedVector J f n) T (∫ z, z.1 * ‖smearedTransform f n z‖ ^ 2 ∂σ) := by
  have hu := smearedTransform_memLp (joint_transform_memLp hm hq hcap hf hfc) n
  have hx' := smeared_integrable hm hq hcap hf hfc n
  have hx : Integrable (smearedTransform f n) σ := by
    apply (integrable_norm_iff hu.aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using hx' 0
  have hc := spacetimeWindow_compact hfc n
  have hw : Integrable (spacetimeWindow f n) :=
    (spacetimeWindow_smooth hf n).continuous.integrable_of_hasCompactSupport hc
  obtain ⟨hA,he⟩ := transform_timeMoment hm hq hcap hf hfc n
  refine physical K H hT hl hs hσ hx hx' hw hc hA (he.trans ?_) ?_
  · rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  intro t _ θ s
  have ho := hu.coeFn_toLp.trans (.of_forall fun z => (spacetimeWindow_transform f n z).symm)
  obtain ⟨v,hv,hv'⟩ := hB (spacetimeWindow f n) _ ho t θ s
  rw [smearedVector,dite_eq_left hu]
  exact diagonal_eq J hx hw hu.coeFn_toLp hv hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
end
