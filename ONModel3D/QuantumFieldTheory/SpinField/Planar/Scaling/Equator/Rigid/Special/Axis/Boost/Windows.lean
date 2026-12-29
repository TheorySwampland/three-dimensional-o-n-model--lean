module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Windows

/-! The axis experiment uses a single physical embedding. Translation
of the time variable moves the support and preserves the energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open Filter MeasureTheory NonzeroQFT Vacuum Margin
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {q C : ℝ} {σ : Measure EnergyPoint} {τ : Measure ℝ}

def Localizes (G : Ground E) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) : Prop :=
  ∀ (w : Event → ℝ) (u : Lp ℂ 2 σ), ContDiff ℝ ∞ w → HasCompactSupport w →
    (⇑u =ᵐ[σ] fun z => ∫ p, (w p:ℂ) * wave (Turn.origin p z)) →
    ∀ T > (0:ℝ), location 0 '' tsupport w ⊆ cone (vertical T) →
      J u ∈ network G (cone (vertical T))

theorem windows [SigmaFinite σ] (K : Kinematics G) (H : Shift G)
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} (hl : Localizes G J) (hB : Transports G J)
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (hc : Chart (network G)) (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) :
    Transfer.Windows τ (fun _ => network G) (fun a => Margin.vector (shiftedEmbedding J a)) := by
  have hloc (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
      (hfc : HasCompactSupport f) (n : ℕ)
      (hsup : location a '' tsupport (spacetimeWindow f n) ⊆ cone (vertical (a + d))) :
      smearedVector (shiftedEmbedding J a) f n ∈ network G (cone (vertical (a + d))) := by
    let g (s : ℝ) := f (s - a)
    have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.sub contDiff_const)
    have hgc : HasCompactSupport g := hfc.comp_homeomorph (Homeomorph.subRight a)
    have hu := smearedTransform_memLp (joint_transform_memLp hm hq hcap hg hgc) n
    rw [smearedVector_shift,smearedVector,dite_eq_left hu]
    apply hl _ _ (spacetimeWindow_smooth hg n) (spacetimeWindow_compact hgc n)
      (hu.coeFn_toLp.trans (.of_forall fun z => (spacetimeWindow_transform g n z).symm))
      _ (add_pos ha hd)
    simpa only [g,location_shift] using hsup
  refine Margin.windows (shiftedEmbedding J) hm hq hcap hc hloc ?_
  intro f hf hfc _
  filter_upwards [eventually_gt_atTop 0] with d hd
  filter_upwards [eventually_gt_atTop 0] with a ha
  intro n hsup
  have hmem := hloc a d ha hd f hf hfc n hsup
  rw [smearedVector_shift] at hmem
  let g (s : ℝ) := f (s - a)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.sub contDiff_const)
  have hgc : HasCompactSupport g := hfc.comp_homeomorph (Homeomorph.subRight a)
  obtain ⟨hn,hv⟩ := window K H hB hs hσ hm hq hcap hg hgc n (add_pos ha hd) hmem
  have he (z : EnergyPoint) : ‖smearedTransform g n z‖ = ‖smearedTransform f n z‖ := by
    unfold g
    rw [smearedTransform,smearedTransform,transform_translate,mul_assoc,norm_mul,
      norm_timePhaseSymbol,one_mul]
  simp_rw [he] at hv
  dsimp only
  rw [smearedVector_shift]
  exact ⟨hn,hv.finite,hv.wedgeForm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
end
