module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Margin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Split the deterministic variation at the same coarse mean into
the radial part and the transverse part. The transverse estimate uses
the slope of the new table, which is fixed before taking the width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : State} {Δ : ℝ} {ψ : RealTest}

open Gain (collect)

theorem deterministic (hν : IsFreeBoundaryState betaChi ν) (e : Tag.Gain)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hΔ : Δ < 3) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ}
      {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {ε₀ d₀ : ℝ} (_h : Tag.Fits ν ε₀ f R e d₀),
    ∃ δ > (0:ℝ), ∀ η > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀,
      ∀ {J : Type} [Fintype J] (u : J → RealTest),
      (∀ j x, 3/8 < ‖x‖ → u j x = 0) → ∀ B ≥ (0:ℝ), ∃ L > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits),
      (∃ M ≥ (0:ℝ), ∀ a, Noise.Control (fun x => (U x).mass a) M) →
      (∀ a x, ‖fderiv ℝ (fun y => (U y).mass a) x‖ ≤ B) →
      (∀ x, ‖x‖ ≤ L → ∀ a, ‖fderiv ℝ (fun y => (U y).mass a) x -
        fderiv ℝ (fun y => (Normalize.table J t (Tag.channel e R freq) y).mass a) x‖ ≤ ε) →
      ∀ᶠ m : ℕ in atTop,
        let z := (width m:ℝ)^Δ
        ∀ {l : ℕ} {P : Sensor (A × Tag.Bits) 0 l} {X : Fin 2 → Observable} {d : ℝ},
          Tag.Ready ν (1/2) 2 u m z t l → Admissible ν ψ e freq δ P →
          VectorTest (box l) X → 0 ≤ d →
          (∀ i, (∫ σ, |X i σ| ∂(freeCube (reference l)).toMeasure) ≤ d) →
          ∀ a, let φ := fun x => (U x).mass a
               let Y := Mask.vector ψ f u m z P 0
               let Z := collect l m (Mask.coefficient m (Tag.menu ψ f) u) z (X ∘ Tag.color)
               Gain.projected (combine m l) (fun σ => fderiv ℝ φ (Y σ) (Z σ)) ≤ η*d := by
  obtain ⟨K,B,E,α,C,rates,g⟩ := Meet.Restart.Tagged.rate hν
  obtain ⟨b,hb,hb'⟩ := Gain.signed_marker rates g h₀ hn e.pos
  obtain ⟨c,hc,hc'⟩ := Gain.split_velocity rates g h₀ hn e.pos
  obtain ⟨a,ha,ha'⟩ := radial hν e h₀ hn hΔ
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  refine ⟨min (min b c) a,lt_min (lt_min hb hc) ha,?_⟩
  intro freq hf A _ _ q r f R ε₀ d₀ h
  obtain ⟨N,hN,hmargin⟩ := Gain.margin h hψ
  have hbc := hf.2.trans (min_le_left (min b c) a)
  obtain ⟨β,D,hβ,_,hu⟩ := hb' freq ⟨hf.1,hbc.trans (min_le_left _ _)⟩
  obtain ⟨χ,M,hχ,hM,hmk⟩ := hc' freq ⟨hf.1,hbc.trans (min_le_right _ _)⟩
  obtain ⟨δ,hδ,hpr⟩ := ha' freq ⟨hf.1,hf.2.trans (min_le_right _ _)⟩ h
  refine ⟨min (min β χ) δ,lt_min (lt_min hβ hχ) hδ,fun η hη => ?_⟩
  have hmpos := zero_lt_one.trans_le hM
  let θ := η / (M+M)
  have hθ := div_pos hη (add_pos hmpos hmpos)
  obtain ⟨T,hT,ht'⟩ := hpr θ hθ
  refine ⟨T,hT,?_⟩
  intro t ht J _ u htest F hF
  obtain ⟨L,hL,ε,hε,hlookup⟩ := ht' t ht u F hF
  refine ⟨L,hL,ε,hε,?_⟩
  rintro U ⟨G,hG,hnoise⟩ hU he
  obtain ⟨W,hW,hweights⟩ := Gain.weights (Tag.menu ψ f) u
  filter_upwards [hlookup U ⟨G,hG,hnoise⟩ hU he,hmargin u htest,
    Gain.linear hH hp g (Tag.Slot (Piece.Row q r) J) D hW (hF.trans (le_max_left F G)) hN hθ]
      with m hr hwall hs
  intro z l P X d hready hP hx hd hx' a φ Y Z
  let w := Mask.coefficient m (Tag.menu ψ f) u
  let j : Tag.Slot (Piece.Row q r) J → Fin 2 := Tag.color
  have h₁ := hP.2.2.trans (min_le_left _ _)
  have hv := hP.1.vector
  have hy := (hu hready.radius _ hv hP.1.marker.bound (h₁.trans (min_le_left _ _))).1
  have hym (i) : Gain.Marker ν l (Tag.average P i) D :=
    ⟨hv.continuous i,hv.support i,hP.1.marker.bound i,fun r hr => hy r hr i⟩
  obtain ⟨γ,hγ,hres⟩ := hmk hready.radius _ hv hP.1.marker.bound
    (h₁.trans (min_le_right _ _)) X hx d hd hx'
  have hD : Continuous (fderiv ℝ φ) := Gain.slope_continuous (hnoise a)
  have hratio : |Stair.multiplier ν m l z| ≤ 2 :=
    (abs_of_pos ((by norm_num : (0:ℝ) < 1/2).trans_le hready.ratio.1)).trans_le hready.ratio.2
  have hs' := hs (X := fun i => X (j i) - γ • Tag.average P (j i))
    (Y := Tag.average P ∘ j) (w := w) hready.radius (mul_nonneg hmpos.le hd)
    hratio hwall (fun i => hres (j i)) (fun i => hym (j i)) (hweights m) hD
    (fun x => (hU a x).trans (le_max_left _ _))
    (fun x y => ((hnoise a).slope x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hr' : Gain.projected (combine m l) (fun σ =>
      fderiv ℝ φ (collect l m w z (Tag.average P ∘ j) σ)
        (collect l m w z (Tag.average P ∘ j) σ)) ≤ θ := by
    rw [Gain.Private.collect_eq]
    exact hr hready ⟨hP.1,hP.2.1,hP.2.2.trans (min_le_right _ _)⟩ a
  have hh := Gain.decompose (X := X ∘ j) (Y := Tag.average P ∘ j)
    (fun i => hv.continuous (j i)) hD (fun i => (hres (j i)).continuous)
    hγ hθ.le hr' hs'
  rw [Gain.Private.collect_eq l m w j z (Tag.average P),
    show θ*(M+M) = η from div_mul_cancel₀ _ (add_pos hmpos hmpos).ne'] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end
