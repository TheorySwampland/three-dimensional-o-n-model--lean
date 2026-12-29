module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Pose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Support

/-! The original screen reports use the limiting placement and have
support inside the prescribed enlarged physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi boxSum)
open StatisticalMechanics
open Plane (place)
open Prior.Square (below)
open Window
open Ramp (Panel truth)
open Recovery.Block.Screen (region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

open scoped Topology

theorem localized_reports {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop)
    (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ cell) {a : Circle}
    (ha : Tendsto (fun i => (ω i).1) U (𝓝 a)) {F G X : Set ℂ}
    (hF : Sweep.Window F) (hG : Sweep.Window G) (hX : IsOpen X) (hw : Sweep.Window X)
    (hFX : closure F ⊆ X) (hsep : Disjoint (closure F) (closure G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∃ H : ℝ, 0 < H ∧ ∀ᶠ i in U,
      ∀ e : QFTModel.ONModel3D.Site × QFTModel.ONModel3D.Site,
      let N := exp (t i)
      let r := ⌊N/(J:ℝ)⌋₊
      let A := (sites (ω i) (magnify N F)).image place
      let B := (sites (ω i) (magnify N G)).image place
      let V := region A (800*r)
      let Z := rect e \ (A ∪ B)
      let E := (Ramp.White.table hν (boxSum ν r)).H
      (∀ x ∈ V, N⁻¹ • embed (below x) ∈ rotation a ⁻¹' X) ∧
      ∃ Y W : Panel, Y.Fits V H ∧ W.Fits V H ∧ Disjoint Y.support W.support ∧
        cmi E (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε ∧
        cmi E (truth Y.support) (truth Z ∪ W.read) (truth A) ≤ ε := by
  have hN : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  obtain ⟨K,hK,hKX,hpos⟩ := pose_closed hN hω ha hF hX hFX
  have hc : IsCompact K := by
    rw [← hK.closure_eq]
    exact (hw.bounded.subset hKX).isCompact_closure
  obtain ⟨J₀,hJ₀,hs⟩ := screen_support hc hX hKX
  obtain ⟨J₁,hJ₁,hrep⟩ := sampled_reports hν hF hG hsep hε
  refine ⟨max J₀ J₁,hJ₀.trans (le_max_left _ _),fun J hJ => ?_⟩
  obtain ⟨H,hH,hr⟩ := hrep J ((le_max_right _ _).trans hJ)
  refine ⟨H,hH,?_⟩
  filter_upwards [hpos,hN.eventually hr] with i hi hi'
  intro e
  exact ⟨hs J ((le_max_left _ _).trans hJ) a (exp (t i)) (exp_pos _) _ hi,hi' (ω i) (hω i) e⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
