module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Ideal.Mean

/-! The hypotheses on the two magnetic rows now consist only of
actual visits, alignment and the same sine calibration tolerance.
Every signed difference uses a common exterior test. -/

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

def TwoRows {ν : State} (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (μ : FieldLaw 2) (ψ : RealTest) (Δ e freq δ M a₀ W ξ : ℝ) (m : ℕ) : Prop :=
  ∀ {l : Filter ℕ} [l.NeBot] {D : ℕ → ℕ} {A : Type} [Fintype A]
    {P Q : ∀ k, Sensor (A × Tag.Bits) 0 (D k)} {X Y : Fin 2 → Sphere.Row},
    Tendsto D l atTop → Sphere.Wall.Dilation ν D l Δ →
    HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) μ →
    (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j)) →
    (∀ k, Tag.Aligned (D k) (P k).read) →
    (∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j)) →
    (∀ k, Tag.Aligned (D k) (Q k).read) →
    Near ν D l ψ e freq δ (fun k => Tag.average (P k)) →
    Near ν D l ψ e freq δ (fun k => Tag.average (Q k)) →
    Relative μ m Δ W ξ M a₀ (X 0) (Y 0)

variable {ν : State} {S : LatticeFamily} {μ : FieldLaw 2} {ψ : RealTest}
    {α C K A B Δ e d : ℝ}

theorem two_rows (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (hc : ConformalLaw μ Δ) (hp : Sphere.Positive μ Δ)
    (hΔ : 0 ≤ Δ) (hu : Δ ≤ 1) (hψ : Pack.Probe μ ψ)
    (hU : (Sphere.magnetic ψ).square μ) (hd : 0 < d)
    (href : ∀ s : Spacing, s.val ≤ 1 →
      d * s.val^(2*Δ) ≤ Sphere.form μ Δ s ((Sphere.magnetic ψ).anchor Δ)
        ((Sphere.magnetic ψ).anchor Δ))
    (he : 0 < e) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ δ M a₀ : ℝ, 0 < δ ∧ 0 < M ∧ 0 < a₀ ∧
      ∀ W ξ : ℝ, 0 < ξ → ∀ᶠ m : ℕ in atTop,
        TwoRows g.free S μ ψ Δ e freq δ M a₀ W ξ m := by
  obtain ⟨f,hf,h⟩ := Sphere.Wall.radial r g ht hS hc hΔ hψ hU he
  refine ⟨f,hf,fun freq hfreq hf' => ?_⟩
  obtain ⟨δ,R,lo,hi,C₁,C₂,hδ,hR,hR',hlo,hhi,_,hC₂,hf₁⟩ := h freq hfreq hf'
  obtain ⟨M,a₀,hM,ha₀,hcomp⟩ := Sphere.Wall.relative hp hc hu g.pos hd hR hR'
    (Sphere.magnetic_cell hψ) hU (Sphere.magnetic_pair hψ) href hlo hhi C₁ hC₂
  refine ⟨δ,M,a₀,hδ,hM,ha₀,fun W ξ hξ => ?_⟩
  filter_upwards [hcomp W ξ hξ] with m hm
  intro l _ D Z _ P Q X Y hD hz hl hP hp' hQ hq hn hn'
  exact hm (X 0) (Y 0) (hP 0).localCell (hQ 0).localCell (hP 0).bounded (hQ 0).bounded
    (hf₁ hD hz hl (fun k => (hp' k).vector) (fun k => (hp' k).marker.bound 0) hn
      (Ideal.marker hS hP hp' 0) (hP 0).bounded)
    (hf₁ hD hz hl (fun k => (hq k).vector) (fun k => (hq k).marker.bound 0) hn'
      (Ideal.marker hS hQ hq 0) (hQ 0).bounded)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
end
