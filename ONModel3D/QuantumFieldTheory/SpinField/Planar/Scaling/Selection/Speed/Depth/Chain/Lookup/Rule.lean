module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Contract

/-! The same endpoint approximates the ideal reader, contracts ordinary
rows and damps signed variations. Choose the accuracy on the largest of
the three boxes before setting the lattice width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ η : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

/-- Calibration on every free exterior law, uniformly over the
restart pattern. In particular the alphabet need not be fixed when
the frequency of the auxiliary bits is chosen. -/
def LocalMatch (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq τ : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) : Prop :=
  ∀ L : ℕ, ∀ P : ℕ → Prop, (∀ n, P n → accepted ν g m z t L n) →
    ∀ n : ℕ, Single.Near τ (masked hν hS h hψ P freq g m z D L n)
      (Tag.ideal ν ψ f R h.continuous e freq (radius m L n))

theorem rules (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (e : Tag.Gain) (hψ : Stair.Interior ψ)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hw : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hΔ : Δ < 3/4) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ}
      {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {ε d : ℝ} (h : Tag.Fits ν ε f R e d),
    ∃ δ > (0:ℝ), ∀ τ T η : ℝ, 0 < τ → 0 < T → 0 < η →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest),
      (∀ j x, 3/8 < ‖x‖ → g j x = 0) →
      let F := Normalize.table J t (Tag.channel e R freq)
      ∃ L ≥ (0:ℝ), (∀ a, Noise.Control (fun x => (F x).mass a) L ∧
        ∀ x, ‖fderiv ℝ (fun y => (F y).mass a) x‖ ≤ L) ∧
      ∃ H > (0:ℝ), ∃ ξ > (0:ℝ), ∀ D, Approximation F L H ξ D →
        ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
          Joint hν hS h hψ freq δ τ g m z t η D ∧
          LocalMatch hν hS h hψ freq (min d (min τ δ)) g m z t D := by
  obtain ⟨a,ha,h₁⟩ := Lookup.contract hν h₀ hn hΔ e
  obtain ⟨b,hb,h₂⟩ := Signed.contract hν e h₀ hn hw hΔ
  obtain ⟨c,hc,h₃⟩ := Single.uniform hν hS hψ h₀ hn hΔ e
  refine ⟨min (min a b) c,lt_min (lt_min ha hb) hc,?_⟩
  intro freq hf A _ _ q r f R ε d h
  have hab := hf.2.trans (min_le_left _ _)
  obtain ⟨δ,hδ,hctr⟩ := h₁ freq ⟨hf.1,hab.trans (min_le_left _ _)⟩ f R h.analytic h.channel_stable
  obtain ⟨u,hu,hsg⟩ := h₂ freq ⟨hf.1,hab.trans (min_le_right _ _)⟩ h
  refine ⟨min δ u,lt_min hδ hu,fun τ T η hτ hT hη => ?_⟩
  obtain ⟨r₀,hr,hr'⟩ := hctr (1/4) (by norm_num)
  obtain ⟨s,hs,hs'⟩ := hsg η hη
  obtain ⟨t,ht,ht₁,ht₂,ht'⟩ :=
    h₃ freq hf.1 (hf.2.trans (min_le_right _ _)) h (min τ (min δ u)) (min T (min r₀ s))
      (lt_min hτ (lt_min hδ hu)) (lt_min hT (lt_min hr hs))
  have ht'₂ := ht₂.trans (min_le_right _ _)
  refine ⟨t,ht,ht₁,ht₂.trans (min_le_left _ _),?_⟩
  intro J _ g hg F
  obtain ⟨L,hL,hF,R₁,hR₁,ξ₁,hξ₁,hpair⟩ := hr' t ⟨ht,ht'₂.trans (min_le_left _ _)⟩ g
  let G := (Fintype.card (Tag.Slot (Piece.Row q r) J) : ℝ)*L
  obtain ⟨R₂,hR₂,ξ₂,hξ₂,hsign⟩ :=
    hs' t ⟨ht,ht'₂.trans (min_le_right _ _)⟩ g hg G (by unfold G; positivity)
  obtain ⟨R₃,hR₃,ξ₃,hξ₃,hsingle⟩ := ht' g
  refine ⟨L,hL,hF,max R₁ (max R₂ R₃),lt_max_of_lt_left hR₁,
    min ξ₁ (min ξ₂ ξ₃),lt_min hξ₁ (lt_min hξ₂ hξ₃),?_⟩
  intro D hD
  obtain ⟨_,_,hsm⟩ := hD.smooth
  obtain ⟨_,hk⟩ := hD.stable
  have hx := hD.mono (le_max_left _ _) (min_le_left _ _)
  have hy := hD.mono (le_max_right _ _) (min_le_right _ _)
  have h₄ := hy.mono (le_max_left _ _) (min_le_left _ _)
  have h₅ := hy.mono (le_max_right _ _) (min_le_right _ _)
  filter_upwards [hpair hsm hD.slope (fun x hx' a => (hx.close x hx' a).2),
    hsign D hD.smooth hD.slope (fun x hx' a => (h₄.close x hx' a).2),
    hsingle D hk hD.balanced (fun x hx' a => (h₅.close x hx' a).1)] with m hA hB hC
  refine ⟨⟨⟨?_,fun l P hp n => ⟨(hC l P hp n).1,(hC l P hp n).2.1⟩⟩,?_⟩,
    fun l P hp n => (hC l P hp n).2.2⟩
  · intro l P Q hy hP hQ
    exact hA hy (Gain.admissible_mono hP (min_le_left _ _))
      (Gain.admissible_mono hQ (min_le_left _ _))
  · intro l P V w hy hP hcP hV
    exact hB hy (Gain.admissible_mono hP (min_le_right _ _)) hcP hV
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
