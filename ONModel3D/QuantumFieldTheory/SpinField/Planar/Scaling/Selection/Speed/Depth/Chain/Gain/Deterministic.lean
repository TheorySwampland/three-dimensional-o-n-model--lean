module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Decomposition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Margin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The full deterministic derivative has arbitrarily small first
moment after projection to the enclosing wall. Frequency and
admissibility are chosen before the target error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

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

variable {ν : State} {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {Δ ε₀ d₀ : ℝ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}

theorem deterministic (hν : IsFreeBoundaryState betaChi ν) (h : Tag.Fits ν ε₀ f R e d₀)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hΔ : Δ < 3) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀,
      ∀ {J : Type} [Fintype J] (u : J → RealTest),
        (∀ j x, 3/8 < ‖x‖ → u j x = 0) → ∀ᶠ m : ℕ in atTop,
        let z := (width m:ℝ)^Δ
        ∀ {l : ℕ} {P : Sensor (A × Tag.Bits) 0 l} {X : Fin 2 → Observable} {d : ℝ},
        Tag.Ready ν (1/2) 2 u m z t l → Admissible ν ψ e freq δ P →
        VectorTest (box l) X → 0 ≤ d →
        (∀ i, (∫ σ, |X i σ| ∂(freeCube (reference l)).toMeasure) ≤ d) →
        ∀ a, let φ := fun x => (Normalize.table J t (Tag.channel e R freq) x).mass a
             let Y := Mask.vector ψ f u m z P 0
             let Z := collect l m (Mask.coefficient m (Tag.menu ψ f) u) z (X ∘ Tag.color)
             projected (combine m l) (fun σ => fderiv ℝ φ (Y σ) (Z σ)) ≤ ε*d := by
  obtain ⟨K,B,E,α,C,rates,g⟩ := Meet.Restart.Tagged.rate hν
  obtain ⟨b,hb,hb'⟩ := signed_marker rates g h₀ hn e.pos
  obtain ⟨c,hc,hc'⟩ := split_velocity rates g h₀ hn e.pos
  obtain ⟨a,ha,ha'⟩ := primary rates g h₀ hn e hΔ f R h.analytic h.channel_stable
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨N,hN,hmargin⟩ := margin h hψ
  refine ⟨min (min b c) a,lt_min (lt_min hb hc) ha,fun freq hf => ?_⟩
  have hbc := hf.2.trans (min_le_left (min b c) a)
  obtain ⟨β,U,hβ,_,hu⟩ := hb' freq ⟨hf.1,hbc.trans (min_le_left _ _)⟩
  obtain ⟨χ,M,hχ,hM,hmk⟩ := hc' freq ⟨hf.1,hbc.trans (min_le_right _ _)⟩
  obtain ⟨δ,hδ,hpr⟩ := ha' freq ⟨hf.1,hf.2.trans (min_le_right _ _)⟩
  refine ⟨min (min β χ) δ,lt_min (lt_min hβ hχ) hδ,fun ε hε => ?_⟩
  have hmpos := zero_lt_one.trans_le hM
  let η := ε / (M+M)
  have hη : 0 < η := div_pos hε (add_pos hmpos hmpos)
  obtain ⟨T,hT,ht'⟩ := hpr η hη
  obtain ⟨_,hstable⟩ := h.channel_stable freq
  refine ⟨min T 1,lt_min hT one_pos,?_⟩
  intro t ht J _ u htest
  obtain ⟨L,hL,hcoord⟩ := smooth J ht.1 (ht.2.trans (min_le_right _ _)) hstable
    (Tag.channel_analytic e R freq h.analytic)
  obtain ⟨W,hW,hweights⟩ := weights (Tag.menu ψ f) u
  filter_upwards [ht' t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ u,hmargin u htest,
    linear hH hp g (Tag.Slot (Piece.Row q r) J) U hW hL hN hη] with m hr hwall hs
  intro z l P X d hready hP hx hd hx' a φ Y Z
  let w := Mask.coefficient m (Tag.menu ψ f) u
  let j : Tag.Slot (Piece.Row q r) J → Fin 2 := Tag.color
  have h₁ := hP.2.2.trans (min_le_left _ _)
  have hv := hP.1.vector
  have hy := (hu hready.radius _ hv hP.1.marker.bound (h₁.trans (min_le_left _ _))).1
  have hym (i) : Marker ν l (Tag.average P i) U :=
    ⟨hv.continuous i,hv.support i,hP.1.marker.bound i,fun R hR => hy R hR i⟩
  obtain ⟨γ,hγ,hres⟩ := hmk hready.radius _ hv hP.1.marker.bound
    (h₁.trans (min_le_right _ _)) X hx d hd hx'
  have hc := hcoord a
  have hD : Continuous (fderiv ℝ φ) := slope_continuous hc.1
  have hratio : |Stair.multiplier ν m l z| ≤ 2 :=
    (abs_of_pos ((by norm_num : (0:ℝ) < 1/2).trans_le hready.ratio.1)).trans_le hready.ratio.2
  have hs' := hs (X := fun i => X (j i) - γ • Tag.average P (j i))
    (Y := Tag.average P ∘ j) (w := w) hready.radius (mul_nonneg hmpos.le hd)
    hratio hwall (fun i => hres (j i)) (fun i => hym (j i)) (hweights m) hD hc.2 hc.1.slope
  have hr' : projected (combine m l) (fun σ =>
      fderiv ℝ φ (collect l m w z (Tag.average P ∘ j) σ)
        (collect l m w z (Tag.average P ∘ j) σ)) ≤ η := by
    rw [Private.collect_eq]
    exact hr hready ⟨hP.1,hP.2.1,hP.2.2.trans (min_le_right _ _)⟩ a
  have he := decompose (X := X ∘ j) (Y := Tag.average P ∘ j)
    (fun i => hv.continuous (j i)) hD (fun i => (hres (j i)).continuous)
    hγ hη.le hr' hs'
  rw [Private.collect_eq l m w j z (Tag.average P),
    show η*(M+M) = ε from div_mul_cancel₀ _ (add_pos hmpos hmpos).ne'] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
