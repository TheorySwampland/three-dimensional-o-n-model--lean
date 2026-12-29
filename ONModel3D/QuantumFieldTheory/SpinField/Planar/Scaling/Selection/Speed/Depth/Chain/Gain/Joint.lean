module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Rule

/-! Choose the same channel, neighborhood and normalization for
running histories and signed velocities on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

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
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


omit [MeasurableSpace A] in
theorem admissible_mono {θ : ℝ} {P : Sensor (A × Tag.Bits) 0 L}
    (hP : Admissible ν ψ e freq θ P) (hθ : θ ≤ δ) :
    Admissible ν ψ e freq δ P :=
  ⟨hP.1,hP.2.1,hP.2.2.trans hθ⟩

theorem restrict {θ : ℝ}
    (u : Rule hν hS h hψ freq δ (min τ θ) g m z t) (hθ : θ ≤ δ) :
    Rule hν hS h hψ freq θ τ g m z t where
  contracts hr hp hq := u.contracts hr (admissible_mono hp hθ) (admissible_mono hq hθ)
  calibrated L P hP n := by
    obtain ⟨hp,hq⟩ := u.calibrated L P hP n
    exact ⟨hp,hq.mono (min_le_min_left _ (min_le_left _ _))⟩

structure Joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq δ τ : ℝ) (g : J → RealTest) (m : ℕ) (z t η : ℝ) : Prop where
  rule : Rule hν hS h hψ freq δ τ g m z t
  signed : Shrinks ν ψ f R e freq δ g m z t η

theorem rules (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hw : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hΔ : Δ < 3/4) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∃ δ > (0:ℝ), ∀ τ T η : ℝ, 0 < τ → 0 < T → 0 < η →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧
      ∀ {J : Type} [Fintype J] (g : J → RealTest),
      (∀ j x, 3/8 < ‖x‖ → g j x = 0) → ∀ᶠ m : ℕ in atTop,
        Joint hν hS h hψ freq δ τ g m ((width m:ℝ)^Δ) t η := by
  obtain ⟨a,ha,h₁⟩ := Chain.rules hν hS h hψ h₀ hn hΔ
  obtain ⟨b,hb,h₂⟩ := contract hν h h₀ hn hw hΔ
  refine ⟨min a b,lt_min ha hb,fun freq hf => ?_⟩
  obtain ⟨δ,hδ,hc⟩ := h₁ freq ⟨hf.1,hf.2.trans (min_le_left _ _)⟩
  obtain ⟨u,hu,hs⟩ := h₂ freq ⟨hf.1,hf.2.trans (min_le_right _ _)⟩
  refine ⟨min δ u,lt_min hδ hu,fun τ T η hτ hT hη => ?_⟩
  obtain ⟨v,hv,hv'⟩ := hs η hη
  obtain ⟨t,ht,ht',htT,hc'⟩ := hc (min τ (min δ u)) (min T v)
    (lt_min hτ (lt_min hδ hu)) (lt_min hT hv)
  refine ⟨t,ht,ht',htT.trans (min_le_left _ _),?_⟩
  intro J _ g hg
  filter_upwards [hc' g,hv' t ⟨ht,htT.trans (min_le_right _ _)⟩ g hg] with m hr hV
  refine ⟨restrict hr (min_le_left _ _),?_⟩
  intro L P V a hready hP hcP hvel
  exact hV hready (admissible_mono hP (min_le_right _ _)) hcP hvel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
