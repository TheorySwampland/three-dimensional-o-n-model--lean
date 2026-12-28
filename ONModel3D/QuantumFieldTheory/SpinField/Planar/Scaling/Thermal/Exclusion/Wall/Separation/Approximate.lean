module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Shortfall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mutual

/-! A single continuous test of each approximate density suffices to
reverse the comparison. An arbitrary event on the angular table need
not have any prescribed joint lift. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} {D : ι → Set Site} {μ ν : ι → Measure Spin}
  {X m : ι → Reading} {C δ a : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {M N : Measure Ω}

def Approximates (l : Filter ι) (D : ι → Set Site) (μ ν : ι → Measure Spin)
    (m : ι → Reading) (C δ : ℝ) : Prop :=
  ∀ᶠ i in l, Valid (m i) ∧ DependsOn (m i) (D i) ∧
    ∀ X : Reading, Valid X → DependsOn X (D i) →
      |(∫ σ, X σ ∂ν i) - C * (∫ σ, m i σ * X σ ∂μ i)| < δ

def Projects (l : Filter ι) (μ ν : ι → Measure Spin) (M N : Measure Ω)
    (X : ι → Reading) : Prop :=
  ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, f ω ∈ Set.Icc (0:ℝ) 1) ∧
    Tendsto (fun i => ∫ σ, X i σ ∂μ i) l (𝓝 (∫ ω, f ω ∂M)) ∧
    Tendsto (fun i => ∫ σ, X i σ ∂ν i) l (𝓝 (∫ ω, f ω ∂N))

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem Dominates.of_approximation (h : ∀ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ m,
    Approximates l D μ ν m C δ) : Dominates l D μ ν := by
  intro ε hε
  obtain ⟨c,hc,m,hm⟩ := h _ (half_pos hε)
  refine ⟨ε/2/c,div_pos (half_pos hε) hc,?_⟩
  filter_upwards [hm] with i hi X hx hd he
  have ha := integral_mono ((hi.1.mul hx).int (μ i)) (hx.int (μ i))
    (fun σ => mul_le_of_le_one_left (hx.2 σ).1 (hi.1.2 σ).2)
  have hb := (lt_div_iff₀' hc).mp (ha.trans_lt he)
  linarith only [hb,(abs_lt.mp (hi.2.2 X hx hd)).2]

variable [l.NeBot] [IsFiniteMeasure M] [IsFiniteMeasure N]

theorem compare_density (hac : M ≪ N)
    (h : ∀ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ m, Approximates l D μ ν m C δ ∧
      ∀ c > (0:ℝ), Projects l μ ν M N (fun i σ => shortfall c (m i σ))) :
    Mutual l D μ ν := by
  refine ⟨Dominates.of_approximation (fun δ hd => ?_),?_⟩
  · obtain ⟨C,hc,m,hm,_⟩ := h _ hd
    exact ⟨C,hc,m,hm⟩
  intro ε hε
  obtain ⟨τ,hτ,ht⟩ := small_integral hac (half_pos hε)
  let a := τ/4
  have ha : 0 < a := by unfold a; positivity
  let d := a*ε/4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨C,hc,m,hm,hp⟩ := h _ (lt_min ha hd)
  obtain ⟨f,hf,hf',hu,hv⟩ := hp _ (div_pos hc ha)
  let Y := fun i σ => shortfall (C/a) (m i σ)
  have ht' : (∫ ω, f ω ∂N) ≤ 2*a := by
    apply le_of_tendsto hv
    filter_upwards [hm] with i hi
    have hb := hi.2.2 (Y i) (hi.1.shortfall (div_pos hc ha).le) (shortfall_on hi.2.1)
    have he := (abs_lt.mp hb).2.trans_le (min_le_left ..)
    change (∫ σ, Y i σ ∂ν i) ≤ 2*a
    have hh : C * (∫ σ, m i σ * Y i σ ∂μ i) ≤ a := integral_shortfall hi.1 ha hc
    linarith only [he,hh]
  have he := ht f hf hf' (ht'.trans_lt (by unfold a; linarith only [hτ]))
  refine ⟨d,hd,?_⟩
  filter_upwards [hm,hu.eventually_lt_const he] with i hi hy X hx hs hX
  have hb := (abs_lt.mp (hi.2.2 X hx hs)).1
  have h₁ := recover_shortfall (μ := μ i) hi.1 hx ha hc
  have h₂ := mul_lt_mul_of_pos_left hy ha
  apply (mul_lt_mul_iff_right₀ ha).mp
  have h₃ := min_le_right a d
  have h₄ : d = a*ε/4 := rfl
  linarith only [hb,h₁,h₂,h₃,h₄,hX]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
