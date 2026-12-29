module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Ideal.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Range

/-! Before restoring independent letter noises, compare both actual
means in the same chart. The frequency is fixed before choosing the
auxiliary family, the geometric width and the restart depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory StatisticalMechanics Filter Critical Scaling Layer.Match
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open NonGaussian (betaChi)
open Stress (ConformalLaw)
open Sphere.Wall (Near Relative)
open scoped Topology
local notation "Ω" => SpinConfiguration 2
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open UniqueCFT.Report (Law)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

def Noiseless {ν : State} (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (μ : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (f : I → RealTest)
    (R : Tag.Vector I → Law A) (e : Tag.Gain) (freq δ t : ℝ) (g : J → RealTest)
    (m : ℕ) : Prop :=
  ∀ {l : Filter ℕ} [l.NeBot] {D : ℕ → ℕ}
    {P Q : ∀ k, Sensor (A × Tag.Bits) 0 (D k)} {X Y : Fin 2 → Sphere.Row},
    Tendsto D l atTop → Sphere.Wall.Dilation ν D l Δ →
    HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) μ →
    (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j)) →
    (∀ k, Tag.Aligned (D k) (P k).read) →
    (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j)) →
    (∀ k, Tag.Aligned (D k) (Q k).read) →
    Near ν D l ψ e.val freq δ (fun k => Tag.average (P k)) →
    Near ν D l ψ e.val freq δ (fun k => Tag.average (Q k)) →
    (∀ᶠ k in l, Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t (D k)) →
    ∀ η : ℝ, 0 < η → ∀ᶠ k in l,
      (∫ σ, (Noise.idealGap ψ f R e freq g m ((width m:ℝ)^Δ) t (P k) (Q k) 0 σ)^2
            ∂ν.toMeasure) ≤ (∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure)/16 + η

theorem near_mono {ν : State} {D : ℕ → ℕ} {l : Filter ℕ} {ψ : RealTest}
    {e freq δ δ' : ℝ} {F : ℕ → Fin 2 → Ω → ℝ}
    (h : Near ν D l ψ e freq δ F) (hd : δ ≤ δ') :
    Near ν D l ψ e freq δ' F := h.mono fun _ hk => hk.trans hd

variable {ν : State} {S : LatticeFamily} {μ : FieldLaw 2} {ψ : RealTest}
    {α C K B L Δ d : ℝ} {R : Tag.Vector I → Law A} {e : Tag.Gain}

theorem noiseless (r : Rates ν K B L) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (hc : ConformalLaw μ Δ) (hp : Sphere.Positive μ Δ)
    (hΔ : 0 ≤ Δ) (hu : Δ ≤ 1) (hψ : Pack.Probe μ ψ)
    (hU : (Sphere.magnetic ψ).square μ) (hd : 0 < d)
    (href : ∀ s : Spacing, s.val ≤ 1 →
      d * s.val^(2*Δ) ≤ Sphere.form μ Δ s ((Sphere.magnetic ψ).anchor Δ)
        ((Sphere.magnetic ψ).anchor Δ))
    (f : I → RealTest)
    (hR : ∀ freq : ℝ, ∃ K : ℝ, Draw.Stable (Tag.channel e R freq) K) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      ∀ {J : Type} [Fintype J] (G : J → RealTest), ∀ᶠ m : ℕ in atTop,
        Noiseless g.free S μ Δ ψ f R e freq δ t G m := by
  obtain ⟨u,hu₀,h₁⟩ := two_rows r g ht hS hc hp hΔ hu hψ hU hd href e.pos
  obtain ⟨v,hv₀,h₂⟩ := Stair.single r g ht hψ.positive hψ.nonneg e
  refine ⟨min u v,lt_min hu₀ hv₀,fun freq hf hf' => ?_⟩
  obtain ⟨δ,M,a₀,hδ,hM,ha₀,hcomp⟩ := h₁ freq hf (hf'.trans (min_le_left _ _))
  obtain ⟨γ,b₀,b₁,hγ,hb₀,hb₁,hsingle⟩ := h₂ freq hf (hf'.trans (min_le_right _ _))
  obtain ⟨_,hT⟩ := hR freq
  obtain ⟨T,ht₀,hstep⟩ := Ideal.step g.free ψ f e R freq hT hM hb₀ hb₁ ha₀
  refine ⟨min δ γ,T,lt_min hδ hγ,ht₀,?_⟩
  intro t ht ht' J _ G
  obtain ⟨ξ,hξ,h⟩ := hstep t ht ht' J G
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) G
  filter_upwards [hcomp W ξ hξ,hsingle f G ((t^2)^2) (by positivity)] with m hm hm'
  intro l _ D P Q X Y hD hz hl hP hp' hQ hq hn hn' hready
  obtain ⟨ρ,hρ,he,hw'⟩ := hm hD hz hl hP hp' hQ hq
    (near_mono hn (min_le_left _ _)) (near_mono hn' (min_le_left _ _))
  refine h (m := m) (z := (width m:ℝ)^Δ) (Δ := Δ)
    hS hl.1 hP hp' hQ hq hρ he (fun i => hw' _ (hw m i)) ?_
  filter_upwards [hready,near_mono hn' (min_le_right _ _)] with k hk hk'
  exact ⟨hk.accuracy (FreeExterior.full g.free _),
    hm' (Q k) hk.radius (hq k) hk' hk.ratio⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
end
