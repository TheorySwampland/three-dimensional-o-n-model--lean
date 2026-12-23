module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Source

/-! Start weights at arrival states. The bounds of all loads are supplied by the relative time estimates, so the calm of the marked time is the only further input, both for the active vertex and for the local windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain
open Threshold
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine)
open NearLeg (width)
open scoped ENNReal Topology

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ : I → ℝ≥0∞} {q : I → ℝ} {l : List (I → ℝ≥0∞)}

theorem mass_weight (c : ℝ≥0∞) (σ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (Φ : I → Reading I) :
    mass g (fun a => c * σ a) l Φ q = c * mass g σ l Φ q := by
  simp only [mass,start,mul_assoc,← Finset.mul_sum,mul_div_assoc]

omit [DecidableEq I] in
theorem leg_weight (c : ℝ≥0∞) (τ : I → ℝ≥0∞) :
    leg g (fun b => c * τ b) = fun u r => c * leg g τ u r := by
  funext u r
  simp only [leg,mul_assoc,← Finset.mul_sum]

omit [DecidableEq I] in
theorem beat_weight (c : ℝ≥0∞) (τ : I → ℝ≥0∞) (u y : I) (r : I → ℝ) :
    beat g (fun b => c * τ b) u y r = c * beat g τ u y r := by
  simp only [beat,mul_assoc,← Finset.mul_sum]

theorem load_weight (a b : ℝ≥0∞) (σ τ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) :
    load g (fun x => a * σ x) l (fun y => b * τ y) q = a * b * load g σ l τ q := by
  rw [load,mass_weight,leg_weight,mass_scale g (measurable_leg g τ),mul_assoc]
  rfl
end

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {ρ : ℝ} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

/-- Constants may be moved from the start weight to the terminal weight. -/
theorem Calm.move (h : Calm 𝒰 M ρ σ τ) {a b : ι → ℝ≥0∞} (hab : ∀ i, a i * b i = 1) :
    Calm 𝒰 M ρ (fun i x => a i * σ i x) fun i y => b i * τ i y where
  fixed l φ hl hφ ε hε := by
    obtain ⟨δ,hδ,hd⟩ := h.fixed l φ hl hφ ε hε
    refine ⟨δ,hδ,hd.mono fun i hi T hT hs => ?_⟩
    rw [load_weight,hab,one_mul]
    exact hi T hT hs
  faded l w φ f k hl hw hφ hf hk := by
    refine (h.faded l w φ f k hl hw hφ hf hk).congr fun i => ?_
    have he : (M i).fade φ f k (fun y => b i * τ i y) = fun u r => b i * (M i).fade φ f k (τ i) u r := by
      funext u r
      simp only [Medium.fade,beat_weight,Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [he,mass_weight,mass_scale _ ((M i).measurable_fade φ f k (τ i)),← mul_assoc,hab,one_mul]

/-- The calm of the local bridges in both directions. -/
theorem Calm.spots {κ f : Space → ℝ} (h : Calm 𝒰 M ρ (fun i => (M i).spot f) fun i => (M i).raw κ) :
    Calm 𝒰 M ρ (fun i => (M i).raw f) fun i => (M i).spot κ := by
  let c (i : ι) : ℝ≥0∞ := ENNReal.ofReal (1/((M i).volume^2*(M i).unit))
  have hc (i : ι) : 0 < 1/((M i).volume^2*(M i).unit) := by
    have := (M i).volume_pos
    have := (M i).unit_pos
    positivity
  have hi (i : ι) : (c i)⁻¹ * c i = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hc i)).ne' ENNReal.ofReal_ne_top
  have h' := h.move (a := fun i => (c i)⁻¹) (b := c) hi
  have e₁ : (fun i x => (c i)⁻¹ * (M i).spot f x) = fun i => (M i).raw f := by
    funext i x
    rw [(M i).spot_eq,← mul_assoc,hi,one_mul]
  have e₂ : (fun i y => c i * (M i).raw κ y) = fun i => (M i).spot κ := by
    funext i y
    exact ((M i).spot_eq κ y).symm
  rw [e₁,e₂] at h'
  exact h'

/-- A start weight with bounded readings and calm ways to and from every window. -/
theorem Start.of_calm (hb : ∀ l f, Windows l ρ → Window f ρ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in 𝒰,
      load (M i).graph (σ i) (l.map (M i).mark) ((M i).raw f) (M i).q ≤ C)
    (h₁ : ∀ f, Window f ρ → Calm 𝒰 M ρ σ fun i => (M i).raw f)
    (h₂ : ∀ f, Window f ρ → Calm 𝒰 M ρ (fun i => (M i).raw f) σ) : Start 𝒰 M ρ σ where
  ahead f hf := ⟨_,⟨h₁ f hf,fun l hl => hb l f hl hf⟩,1,ENNReal.one_ne_top,
    fun _ _ => (one_mul _).ge⟩
  behind f hf := ⟨_,⟨h₂ f hf,fun l hl => by
    obtain ⟨C,hC,hc⟩ := hb l.reverse f hl.reverse hf
    refine ⟨C,hC,hc.mono fun i hi => ?_⟩
    rw [load_reverse _ (M i).nonneg,← List.map_reverse]
    exact hi⟩,1,ENNReal.one_ne_top,fun _ _ => (one_mul _).ge⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
