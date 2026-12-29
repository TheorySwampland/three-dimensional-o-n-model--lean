module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Window.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import Mathlib.Tactic.Linarith

/-! The masked reader approximates the same calibrated window in the parent's free box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open MeasureTheory StatisticalMechanics Filter Critical LayerBridge.Surface
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {Δ lo ξ : ℝ}

private theorem two_square {π : State} {X Y Z : Ω → Normalize.Slot (Option I × Fin 2) J → ℝ}
    {b h : ℝ} (hy : Continuous Y) (hz : Continuous Z)
    (hh : ∀ σ, ‖X σ - Y σ‖ ≤ h) (hlo : 0 < lo) (hb : lo ≤ b)
    (he : (lo⁻¹*h)^2 ≤ ξ/4)
    (hv : (∫ σ, ‖b⁻¹ • Y σ - Z σ‖^2 ∂π.toMeasure) ≤ ξ/4) :
    (∫ σ, ‖b⁻¹ • X σ - Z σ‖^2 ∂π.toMeasure) ≤ ξ := by
  have hi := (((hy.const_smul b⁻¹).sub hz).norm.pow 2).integrable_of_hasCompactSupport
    (μ := π.toMeasure) (.of_compactSpace _)
  have hi₁ : Integrable (fun σ => 2 * ‖b⁻¹ • Y σ - Z σ‖^2) π.toMeasure := hi.const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const (2*(lo⁻¹*h)^2)).add hi₁) (.of_forall fun σ => ?_)).trans ?_
  · have hp : ‖b⁻¹ • X σ - b⁻¹ • Y σ‖ ≤ lo⁻¹*h := by
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hlo.le.trans hb))]
      exact mul_le_mul (inv_anti₀ hlo hb) (hh _) (norm_nonneg _) (inv_nonneg.mpr hlo.le)
    have hu := dist_triangle (b⁻¹ • X σ) (b⁻¹ • Y σ) (Z σ)
    simp only [dist_eq_norm] at hu
    have hu' := hu.trans (add_le_add hp le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) hu' 2).trans
      (by rw [Pi.add_apply]; linarith only [sq_nonneg (lo⁻¹*h - ‖b⁻¹ • Y σ - Z σ‖)])
  rw [integral_add' (integrable_const _) hi₁,integral_const,probReal_univ,one_smul,
    integral_const_mul]
  linarith only [he,hv]

private theorem erase_window (ψ : RealTest) (f : I → RealTest) (g : J → RealTest)
    (hlo : 0 < lo) (hΔ : Δ < 3) (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
    ∀ {π : State} {l : ℕ} {A : Type} [Fintype A] {Q : Sensor (A × Tag.Bits) 0 l}
      {b : ℝ} {Z : Ω → Normalize.Slot (Option I × Fin 2) J → ℝ},
      Tag.Aligned l Q.read → lo ≤ b → Continuous Z →
      (∫ σ, ‖b⁻¹ • Noise.vector ψ f g m z Q 0 σ - Z σ‖^2 ∂π.toMeasure) ≤ ξ/4 →
      (∫ σ, ‖b⁻¹ • Mask.vector ψ f g m z Q 0 σ - Z σ‖^2 ∂π.toMeasure) ≤ ξ := by
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  have hh := ((Mask.height_limit |W| hΔ).const_mul lo⁻¹).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  filter_upwards [hh.eventually_le_const (by positivity : 0 < ξ/4)] with m hm
  intro z π l B _ Q b Z hq hb hz hv
  exact two_square (Noise.average_continuous hq.vector.continuous ..) hz
    (Mask.vector_bound ψ f g Δ (hw m) hq) hlo hb hm hv

/-- Calibrate against the full-state marker and test the masked reader in a local free state. -/
theorem window {K B D α C : ℝ} {ψ : RealTest}
    (r : Rates ν K B D) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (hp : 0 < ψ 0) (hn : ∀ p, 0 ≤ ψ p) (e : Tag.Gain) (hΔ : Δ < 3) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ δ lo hi : ℝ, 0 < δ ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → RealTest) (u : J → RealTest)
      (t : ℝ), 0 < t → ∀ᶠ m : ℕ in atTop,
      let z := (width m : ℝ)^Δ
      ∀ {l : ℕ} {D : Type} [Fintype D] (Q : Sensor (D × Tag.Bits) 0 l) {π : State},
        1 ≤ l → Tag.Aligned l Q.read →
        (∫ σ, |Tag.average Q 0 σ - e.val * Real.sin (freq *
          Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ →
        Stair.multiplier ν m l z ∈ Set.Icc (1/2 : ℝ) 2 →
        FreeExterior π (move 0 (box (17*width (combine m l)))) →
        ∃ b ∈ Set.Icc lo hi,
          (∫ σ, ‖b⁻¹ • Mask.vector ψ f u m z Q 0 σ -
            Stair.total ν 0 (combine m l) (Tag.menu ψ f) u Prod.snd 0 σ‖^2 ∂π.toMeasure)
            ≤ (t^2)^2 := by
  obtain ⟨freq₀,hfreq,hsingle⟩ := Window.single r g ht hp hn e
  refine ⟨freq₀,hfreq,?_⟩
  intro freq hf hf'
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,hcal⟩ := hsingle freq hf hf'
  refine ⟨δ,lo,hi,hδ,hlo,hhi,?_⟩
  intro I J _ _ f u t ht
  let ξ := (t^2)^2
  have hξ : 0 < ξ := by unfold ξ; positivity
  filter_upwards [hcal f u (ξ/4) (by positivity),erase_window ψ f u hlo hΔ hξ] with m hm he
  intro z l D _ Q π hl hQ hnear hz hπ
  obtain ⟨b,hb,hr⟩ := hm Q hl hQ hnear hz
  have hparent : Stair.Region π 0 (combine m l) 0 := by
    simpa only [Stair.Region,center,smul_zero,zero_add] using hπ
  exact ⟨b,hb,he hQ hb.1 (Stair.continuous_readings ..) (hr hparent)⟩

/-- The parent testing graph contains the entire window on which the free-state estimate is used. -/
theorem window_free_exterior (L : ℕ) :
    FreeExterior (freeCube (5*width L)) (move 0 (box (17*width L))) := by
  have hm : move 0 (box (17*width L)) = box (17*width L) := by
    ext x
    simpa only [zero_add] using (mem_move (Λ := box (17*width L)) 0 x)
  rw [hm]
  exact FreeExterior.finite (Cut.box_subset (by omega : 17*width L ≤ 4*(5*width L)))
    (Stress.Fixed.exterior 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
