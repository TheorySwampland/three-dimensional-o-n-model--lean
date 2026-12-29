module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Prepare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The common exterior kernel converts uniform screening of tests
into bounded preparations for square-root amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory Matrix InnerProductSpace
open Equator.Loop.Time.Light
open Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Reset
open scoped Real Matrix.Norms.L2Operator

variable {Ω Y Z X : Type} [MeasurableSpace Ω] [Fintype Y] [Fintype Z] [Fintype X]
    [DecidableEq Y] [DecidableEq Z] [DecidableEq X]

def exteriorError (C δ : ℝ) :=
  √(2*C) * √δ + √(4*δ) + √((5 + 2*C)*δ)

open Filter Topology in
theorem exterior_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ exteriorError C δ ≤ ε := by
  have hc : Continuous (exteriorError C) := by unfold exteriorError; fun_prop
  have hz : exteriorError C 0 < ε := by simpa [exteriorError] using hε
  have hl := (hc.continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds hz)
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and hl).exists
  exact ⟨δ,hδ,le_of_lt h⟩

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq X] in
private theorem attach_distance (d : (Y × Z) × X → ℝ) (p : Y × Z → ℝ) (b : Z → X → ℝ)
    (hd : ∀ t, 0 ≤ d t) (hp : ∀ w, 0 ≤ p w) (hb : ∀ z x, 0 ≤ b z x)
    {δ : ℝ} (he : ∑ t, |d t - p t.1 * b t.1.2 t.2| ≤ δ) :
    ‖amplitudeVector (fun t => √(d t)) - Wave.embed (attachLaw p b)‖ ≤ √δ := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans (sum_le_sum fun t _ => ?_) he
  change ‖(√(d t) : ℂ) - (√(p t.1) : ℂ) * (√(b t.1.2 t.2) : ℂ)‖ ^ 2 ≤ _
  rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Real.sqrt_mul (hp t.1)]
  exact Equator.Contact.Outer.Channel.sqrt_sub_sq (hd t) (mul_nonneg (hp _) (hb _ _))

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {A : Ω → ℝ} {w : Ω → Y × Z} {x : Ω → X}

theorem Screened.prepare {C δ : ℝ} (h : Screened ρ A w x Prod.snd C δ)
    (hC : 0 ≤ C) (hA : Integrable A ρ) (hA₀ : ∀ ω, 0 ≤ A ω)
    (hw : Measurable w) (hx : Measurable x) :
    let d := fun ω => (w ω,x ω)
    ∃ T : Matrix (Y × Z) (Y × Z) ℂ, ‖T‖ ≤ √(2*C) ∧
      ‖Wave.rows X T (amplitudeVector fun t => √(deposit ρ (fun _ => 1) d t)) -
        amplitudeVector (fun t => √(deposit ρ A d t))‖ ≤ exteriorError C δ := by
  intro d
  obtain ⟨b,hb,ht,hp,hq,hz⟩ := h.atomic hA hw hx
  let p := deposit ρ (fun _ => 1) w
  let q := deposit ρ A w
  have hp₀ : ∀ u, 0 ≤ p u := deposit_nonneg (fun _ => zero_le_one) _
  have hq₀ : ∀ u, 0 ≤ q u := deposit_nonneg hA₀ _
  obtain ⟨T,hT,hfit⟩ := prepare_rows hp₀ hq₀ hb ht hC hz
  let X₀ := amplitudeVector fun t => √(deposit ρ (fun _ => 1) d t)
  let Y₀ := amplitudeVector fun t => √(deposit ρ A d t)
  let X₁ := Wave.embed (attachLaw p b)
  let Y₁ := Wave.embed (attachLaw q b)
  have hX : ‖X₀-X₁‖ ≤ √δ :=
    attach_distance _ p b (deposit_nonneg (fun _ => zero_le_one) d) hp₀ hb hp
  have hY : ‖Y₁-Y₀‖ ≤ √((5+2*C)*δ) := by
    rw [norm_sub_rev]
    exact attach_distance _ q b (deposit_nonneg hA₀ d) hq₀ hb hq
  let L := Wave.rows X T
  have hL : ‖L‖ ≤ √(2*C) := by
    change ‖toEuclideanCLM (𝕜 := ℂ) (n := (Y × Z) × X) (Edge.tensorRight (Y × Z) X T)‖ ≤ _
    rw [l2_opNorm_toEuclideanCLM]
    exact (NonUnitalStarAlgHom.norm_apply_le (Edge.tensorRight (Y × Z) X) T).trans hT
  refine ⟨T,hT,?_⟩
  calc
    ‖L X₀ - Y₀‖ ≤ ‖L X₀ - Y₁‖ + ‖Y₁ - Y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖L X₀ - L X₁‖ + ‖L X₁ - Y₁‖) + ‖Y₁ - Y₀‖ :=
      add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl
    _ ≤ √(2*C) * √δ + √(4*δ) + √((5+2*C)*δ) := by
      rw [← map_sub]
      exact add_le_add (add_le_add ((L.le_opNorm _).trans
        (mul_le_mul hL hX (norm_nonneg _) (Real.sqrt_nonneg _))) (Real.le_sqrt_of_sq_le hfit)) hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
