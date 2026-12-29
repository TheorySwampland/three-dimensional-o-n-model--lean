module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader

/-! The inverse change of unit transfers every normalized perturbation
to the original field. Conjugacy holds pointwise for each power of the
derivative, so the integral estimates retain their constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Stress Critical Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Restart.Tagged
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Equator.Rigid (normalizedLaw)
open scoped Topology

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}
    {Δ a δ : ℝ} {φ : Group3 →* Equiv.Perm A}
    {W : Reader A} {Q : FieldLaw 2} {c : Spacing}

variable {μ ν : FieldLaw 2} {V : Field 2 → A → ℝ} {r : ℝ}

private def pull (r : ℝ) (V : Field 2 → A → ℝ) (ω : Field 2) := V (r • ω)

private theorem pull_tangent (hr : MeasurePreserving (fun ω : Field 2 => r • ω)
    ν.toMeasure μ.toMeasure) (hv : Tangent μ a φ V) : Tangent ν a φ (pull r V) := by
  refine ⟨fun b => (hv.inside b).comp (scale_local _),?_,fun ω => hv.centered (r • ω),?_⟩
  · filter_upwards [hr.quasiMeasurePreserving.ae hv.symmetry] with ω hω
    exact fun g b => hω g b
  obtain ⟨C,hC⟩ := hv.bounded
  exact ⟨C,fun ω => hC (r • ω)⟩

private theorem inverse_unit (c : Spacing) (hg : 0 < gain Q) :
    MeasurePreserving (fun ω : Field 2 => (gain Q / c.val) • ω)
      (Q.map fun ω => c.val • ω).toMeasure (normalizedLaw Q).toMeasure := by
  refine ⟨(continuous_const_smul _).measurable,?_⟩
  rw [← (Radial.normed_preserves c hg).map_eq,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  have hc : 0 < c.val := c.property
  simp only [Function.comp_def,smul_smul,div_mul_div_cancel₀ hc.ne',
    div_self hg.ne',one_smul]
  exact Measure.map_id

private theorem cancel (c : Spacing) (hg : 0 < gain Q) (ω : Field 2) :
    (c.val / gain Q) • (gain Q / c.val) • ω = ω := by
  have hc : 0 < c.val := c.property
  rw [smul_smul,div_mul_div_cancel₀ hg.ne',div_self hc.ne',one_smul]

private theorem inverse_step (c : Spacing) (hg : 0 < gain Q)
    (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ) :
    G Δ K W (pull (gain Q / c.val) V) =
      pull (gain Q / c.val) (G Δ K (Field.rebase Q c W) V) := by
  funext ω b
  simp only [pull,G,LinearMap.coe_mk,AddHom.coe_mk,rebase_law,scale_child,cancel c hg]

private theorem inverse_power (c : Spacing) (hg : 0 < gain Q)
    (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ) (n : ℕ) :
    ((G Δ K W)^n) (pull (gain Q / c.val) V) =
      pull (gain Q / c.val) (((G Δ K (Field.rebase Q c W))^n) V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,inverse_step c hg]

private theorem inverse_sq (c : Spacing) (hg : 0 < gain Q)
    (hv : ∀ b, Measurable fun ω => V ω b) :
    (∫ ω, Variation (pull (gain Q / c.val) V) ω ^ 2
      ∂(Q.map fun ω => c.val • ω).toMeasure) =
      ∫ ω, Variation V ω ^ 2 ∂(normalizedLaw Q).toMeasure := by
  have hm : Measurable (Variation V) := Finset.measurable_sum _ fun b _ => (hv b).abs
  have ht := inverse_unit c hg
  rw [← ht.map_eq,integral_map ht.measurable.aemeasurable (hm.pow_const 2).aestronglyMeasurable]
  rfl

private theorem inverse_norm (c : Spacing) (hg : 0 < gain Q) (p : ℕ)
    (hv : ∀ b, Measurable fun ω => V ω b) :
    lpNorm (Variation (pull (gain Q / c.val) V)) p (Q.map fun ω => c.val • ω).toMeasure =
      lpNorm (Variation V) p (normalizedLaw Q).toMeasure := by
  have hm : Measurable (Variation V) := Finset.measurable_sum _ fun b _ => (hv b).abs
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := p)
    hm.aestronglyMeasurable (inverse_unit c hg))

theorem Contraction.rebase (hg : 0 < gain Q)
    (h : Contraction (Q.map fun ω => c.val • ω) a φ (G Δ K W)) :
    Contraction (normalizedLaw Q) a φ (G Δ K (Field.rebase Q c W)) := by
  constructor
  · intro V hv
    have h₁ := h.update _ (pull_tangent (inverse_unit c hg) hv)
    rw [inverse_step c hg] at h₁
    have h₂ := pull_tangent (Radial.normed_preserves c hg) h₁
    have hc : 0 < c.val := c.property
    have hi (T : Field 2 → A → ℝ) : pull (c.val / gain Q) (pull (gain Q / c.val) T) = T := by
      funext ω
      rw [pull,pull,smul_smul,div_mul_div_cancel₀ hc.ne',div_self hg.ne',one_smul]
    rwa [hi] at h₂
  intro V hv
  have he := h.quadratic _ (pull_tangent (inverse_unit c hg) hv)
  rw [inverse_step c hg,inverse_sq c hg (G_measurable _ _ _ _ hv.measurable),
    inverse_sq c hg hv.measurable] at he
  exact he

theorem Damped.rebase {p : ℕ} (hg : 0 < gain Q)
    (h : Damped (Q.map fun ω => c.val • ω) a φ (G Δ K W) p) :
    Damped (normalizedLaw Q) a φ (G Δ K (Field.rebase Q c W)) p := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun V hv n => ?_⟩
  have hm (j : ℕ) : ∀ b, Measurable fun ω => (((G Δ K (Field.rebase Q c W))^j) V) ω b := by
    induction j with
    | zero => exact hv.measurable
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact G_measurable _ _ _ _ ih
  have he := h _ (pull_tangent (inverse_unit c hg) hv) n
  rw [inverse_power c hg,inverse_norm c hg p (hm n),inverse_norm c hg p hv.measurable] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
