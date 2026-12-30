module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Contract

/-! Compare nearby magnetic rows with one finite terminal table.
The joint limit on the real state can use a rate chosen independently
of the block width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Wall

open MeasureTheory StatisticalMechanics Filter Critical Recovery.Layer.Match
open Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (one)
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

def Contract {ν : State} (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (μ : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (f : I → RealTest)
    (e : Tag.Gain) (freq δ t : ℝ) (g : J → RealTest)
    (m : ℕ) (θ : ℝ) (U : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)) : Prop :=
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
    (∀ k i, (∫ σ, ((P k).distance (Q k) i σ)^2 ∂ν.toMeasure) =
      ∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure) →
    ∀ η : ℝ, 0 < η → ∀ᶠ k in l,
      let H := Lookup.update ψ f g m ((width m:ℝ)^Δ) U
      (∫ σ, ((one (P k) m H).output.distance (one (Q k) m H).output 0 σ)^2 ∂ν.toMeasure) ≤
        (∫ σ, ((P k).distance (Q k) 0 σ)^2 ∂ν.toMeasure) * θ + η

variable {ν : State} {S : LatticeFamily} {μ : FieldLaw 2} {ψ : RealTest}
    {α C K B L Δ d : ℝ}

theorem contract (r : Rates ν K B L) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (hc : ConformalLaw μ Δ) (hp : Sphere.Positive μ Δ)
    (hΔ : 0 ≤ Δ) (hu : Δ < 3/4) (hψ : Pack.Probe μ ψ)
    (hU : (Sphere.magnetic ψ).square μ) (hd : 0 < d)
    (href : ∀ s : Spacing, s.val ≤ 1 →
      d * s.val^(2*Δ) ≤ Sphere.form μ Δ s ((Sphere.magnetic ψ).anchor Δ)
        ((Sphere.magnetic ψ).anchor Δ))
    (e : Tag.Gain) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ {I A : Type} [Fintype I] [Fintype A] (f : I → RealTest) (R : Tag.Vector I → Law A)
      (_hR : ∀ freq : ℝ, ∃ K : ℝ, Draw.Stable (Tag.channel e R freq) K),
    ∃ δ > (0:ℝ), ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∃ T > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ T →
      ∀ {J : Type} [Fintype J] (G : J → RealTest),
      let F := Normalize.table J t (Tag.channel e R freq)
      ∀ L ≥ (0:ℝ), (∀ a, Noise.Control (fun x => (F x).mass a) L ∧
        ∀ x, ‖fderiv ℝ (fun y => (F y).mass a) x‖ ≤ L) →
      ∃ H > (0:ℝ), ∃ ε > (0:ℝ), ∀ {U : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)} {B : ℝ},
        (∀ a, Noise.Control (fun x => (U x).mass a) B) →
        (∀ a x, ‖fderiv ℝ (fun y => (U y).mass a) x‖ ≤ Fintype.card (Tag.Slot I J)*L) →
        (∀ x, ‖x‖ ≤ H → ∀ a, ‖fderiv ℝ (fun y => (U y).mass a) x -
          fderiv ℝ (fun y => (F y).mass a) x‖ ≤ ε) →
        ∀ᶠ m : ℕ in atTop, Contract g.free S μ Δ ψ f e freq δ t G m θ U := by
  obtain ⟨u,hu₀,h₁⟩ := two_rows r g ht hS hc hp hΔ (hu.le.trans (by norm_num)) hψ
    hU hd href e.pos
  obtain ⟨v,hv₀,h₂⟩ := Stair.single r g ht hψ.positive hψ.nonneg e
  refine ⟨min u v,lt_min hu₀ hv₀,?_⟩
  intro freq hf hf' I A _ _ f R hR
  obtain ⟨δ,M,a₀,hδ,hM,ha₀,hcomp⟩ := h₁ freq hf (hf'.trans (min_le_left _ _))
  obtain ⟨γ,b₀,b₁,hγ,hb₀,hb₁,hsingle⟩ := h₂ freq hf (hf'.trans (min_le_right _ _))
  obtain ⟨_,hT⟩ := hR freq
  refine ⟨min δ γ,lt_min hδ hγ,fun θ hθ hθ' => ?_⟩
  obtain ⟨T,ht₀,hstep⟩ := step g.free ψ f e R freq hT hM hb₀ hb₁ ha₀ hu hθ hθ'
  refine ⟨T,ht₀,?_⟩
  intro t ht ht' J _ G F L' hL hF
  obtain ⟨H,ε,τ,hH,hε,hτ,hpair⟩ := hstep t ht ht' J G L' hL hF
  refine ⟨H,hH,ε,hε,?_⟩
  intro U B' hU' hbound hnear
  obtain ⟨ξ,hξ,h⟩ := hpair hU' hbound hnear
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) G
  have hd' := Mask.erase (ν := ν) ψ f G hb₀ (hu.trans (by norm_num : (3:ℝ)/4 < 3)) hτ
  filter_upwards [hcomp W ξ hξ,hsingle f G (τ/4) (by positivity),hd',h]
    with m hm hm' ho hh
  intro l _ D P Q X Y hD hz hl hP hp' hQ hq hn hn' hready
  obtain ⟨ρ,hρ,he,hw'⟩ := hm hD hz hl hP hp' hQ hq
    (near_mono hn (min_le_left _ _)) (near_mono hn' (min_le_left _ _))
  refine hh hS hl.1 hP hp' hQ hq hρ he (fun i => hw' _ ?_) ?_
  · intro k hk
    have hw₀ := hw m i k hk
    unfold Mask.coefficient Mask.weight
    split
    · exact (abs_zero.trans_le (abs_nonneg _)).trans hw₀
    exact hw₀
  filter_upwards [hready,near_mono hn' (min_le_right _ _)] with k hk hk'
  obtain ⟨b,hb,hb'⟩ := hm' (Q k) hk.radius (hq k) hk' hk.ratio
  exact ⟨hk.accuracy (FreeExterior.full g.free _),b,hb,
    ho (hq k) hb.1 (Stair.continuous_readings ..) hb'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Wall
end
