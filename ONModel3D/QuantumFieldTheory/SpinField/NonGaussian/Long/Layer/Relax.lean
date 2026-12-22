module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Replace

/-! The enlarged endpoint screen is measurable and independent of the next wave at its own depth. At the final depth it covers the actual child screen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

def event (p : Layer) {I : Type} (loc : I → Site) (j : ℕ) (b : Site) (w : List I) : Set Table :=
  {ω | p.fine j → p.near j b ∧ p.passes loc j ω b w}

theorem continuous_gradient (p : Layer) : Continuous p.gradient :=
  (continuous_fderiv_height p.δ p.k₀ p.k p.old).comp (continuous_id.prodMk continuous_const)

theorem measurable_event (p : Layer) (loc : I → Site) (j : ℕ) (b : Site) (w : List I) :
    MeasurableSet (p.event loc j b w) := by
  by_cases hf : p.fine j
  · by_cases hn : p.near j b
    · simp only [event,hf,hn,true_implies,true_and,passes]
      have : OpensMeasurableSpace Coeff := inferInstance
      have : SecondCountableTopology Coeff := inferInstance
      have : OpensMeasurableSpace Table := Pi.opensMeasurableSpace
      have hm (x : Space) : Measurable (fun ω => p.level j ω x) :=
        ((p.continuous_level j).comp (continuous_id.prodMk continuous_const)).measurable
      apply measurableSet_first
      intro z
      by_cases hz : Inside p.origin (8 * p.size 0) (point (loc z))
      · simp only [Function.comp_apply,safe,hz,true_implies]
        exact measurableSet_le (hm _) ((hm _).add ((p.continuous_gradient.norm.measurable).const_mul _))
      simp [safe,hz,-size_zero]
    simp [event,hf,hn]
  simp [event,hf]

theorem Valid.event_replace (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) (c : Coeff) :
    p.replace j ω c ∈ p.event loc j b w ↔ ω ∈ p.event loc j b w := by
  simp only [event,Set.mem_ofPred_eq,passes,safe,Function.comp_def,hp.level_replace hj,
    hp.gradient_replace]

theorem near.bound (hn : p.near j b) : ‖point b - p.origin‖ ≤ 3 * p.size 0 := by
  exact (Inside.norm_sub hn).trans (by linarith only [p.size_le j])

theorem near.center (hn : p.near j b) : ‖Height.center (p.index j) b - p.origin‖ ≤
    4 * p.size 0 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (point b) _).trans ?_
  rw [norm_sub_rev _ (point b)]
  have he : ‖point b - Height.center (p.index j) b‖ ≤ p.size j := center_near _ _
  linarith only [hn.bound,he,p.size_le j]

theorem near.of_tile (p : Layer) (j : ℕ) (hb : tile p.s.v b = tile p.s.v p.anchor) :
    p.near j b := by
  rw [near,origin,← center_congr hb,size_zero]
  exact (inside_cell _ _).mono (le_add_of_nonneg_right (p.size_pos _).le)

theorem Valid.widen (hp : p.Valid) (hb : tile p.s.v b = tile p.s.v p.anchor)
    (he : screen loc p.K 3 p.s (height ω p.δ p.k₀ p.k (p.old ++ [p.s]))
      ‖p.gradient ω‖ b w) : ω ∈ p.event loc p.k b w := by
  have hn := near.of_tile p p.k hb
  have hs : p.index p.k = p.s.u := by unfold index; have := hp.length; omega
  have h₀ := p.size_pos 0
  have hh := hp.lip le_rfl ω (x := Height.center (p.index p.k) b) (y := point b)
    (by linarith only [hn.center,h₀]) (by linarith only [hn.bound,h₀])
  have ht := mul_le_mul_of_nonneg_left (center_near (p.index p.k) b)
    (show (0:ℝ) ≤ 2*‖p.gradient ω‖ by positivity)
  rw [norm_sub_rev] at ht
  have hk : p.size p.k = (2:ℝ)^p.s.u := by rw [size,hs]
  rw [hs] at hh ht
  rw [hp.last] at hh
  have hw := screen_wide (A₁ := 30) he (by
    linarith only [(abs_le.mp hh).2,ht,mul_nonneg
      (by positivity : 0 ≤ (2:ℝ)^p.s.u) (norm_nonneg (p.gradient ω))])
  refine fun _ => ⟨hn,?_⟩
  simpa only [passes,hit,safe,origin,Function.comp_def,size_zero,hk,hp.last,
    ← center_congr hb] using! hw

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
