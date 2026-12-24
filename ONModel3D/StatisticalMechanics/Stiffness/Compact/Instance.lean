module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Thin
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty

/-! The marked potential is a rough random array, and the conductances, the
representatives and their weights form a frame for it.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory
open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {π : SpinConfiguration N → Site → Site} {D : LatticeBond → SpinConfiguration N → ℝ}

theorem height_mem (hβ : 0 ≤ β) {v : SpinSpace N} (hv : ‖v‖ = 1) (σ : SpinConfiguration N)
    (x : Site) : height β 0 (amplitude v σ) x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨height_nonneg hβ le_rfl (amplitude_nonneg _ _) x,
    height_le_one β 0 ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ σ x⟩

theorem measurable_height_axis (hβ : 0 ≤ β) {v : SpinSpace N} (hv : ‖v‖ = 1) (x : Site) :
    Measurable fun σ : SpinConfiguration N => height β 0 (amplitude v σ) x :=
  measurable_height hβ 0 ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ x

theorem conductance_mem (hβ : 0 ≤ β) (e : LatticeBond) (σ : SpinConfiguration N) :
    conductance β E e σ ∈ Set.Icc 0 (2 * β) := by
  have hp := height_mem hβ E.norm_p σ
  have hq := height_mem hβ E.norm_q σ
  have h (x y : Site) : height β 0 (amplitude E.q σ) x * height β 0 (amplitude E.p σ) y ∈
      Set.Icc (0:ℝ) 1 := ⟨mul_nonneg (hq x).1 (hp y).1, 
    (mul_le_of_le_one_right (hq x).1 (hp y).2).trans (hq x).2⟩
  refine ⟨mul_nonneg hβ (add_nonneg (h _ _).1 (h _ _).1), ?_⟩
  rw [mul_comm 2 β]
  exact mul_le_mul_of_nonneg_left (by linarith [(h e.1 (target e)).2, (h (target e) e.1).2]) hβ

theorem measurable_conductance (hβ : 0 ≤ β) (e : LatticeBond) :
    Measurable (conductance β E e) :=
  (((measurable_height_axis hβ E.norm_q _).mul (measurable_height_axis hβ E.norm_p _)).add
    ((measurable_height_axis hβ E.norm_q _).mul (measurable_height_axis hβ E.norm_p _))).const_mul β

theorem elliptic (hβ : 0 < β) (ht : LowerTail β E ν) :
    Elliptic ν.toMeasure (fun q => (2 * β) ^ q) (conductance β E) := by
  refine ⟨fun e => Moderate.of_bound (measurable_conductance hβ.le e).aestronglyMeasurable
    (.of_forall fun σ => ?_), fun e => .of_forall fun σ => (conductance_mem hβ.le e σ).1,
    fun η hη => ?_⟩
  · rw [abs_of_nonneg (conductance_mem hβ.le e σ).1]
    exact (conductance_mem hβ.le e σ).2
  · obtain ⟨t, h0, h⟩ := ht (η / 2) (half_pos hη)
    refine ⟨β * t ^ 2, by positivity, fun e => ?_⟩
    refine (measureReal_mono (s₂ := {σ | height β 0 (amplitude E.p σ) e.1 ≤ t ∨
      height β 0 (amplitude E.q σ) e.1 ≤ t} ∪ {σ | height β 0 (amplitude E.p σ) (target e) ≤ t ∨
        height β 0 (amplitude E.q σ) (target e) ≤ t}) fun σ hσ => ?_).trans
      ((measureReal_union_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (add_halves η)))
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    have h1 : t * t < height β 0 (amplitude E.q σ) e.1 * height β 0 (amplitude E.p σ) (target e) :=
      mul_lt_mul'' hn.1.2 hn.2.1 h0.le h0.le
    have h2 := mul_nonneg (height_mem hβ.le E.norm_q σ (target e)).1
      (height_mem hβ.le E.norm_p σ e.1).1
    have h3 : β * (height β 0 (amplitude E.q σ) e.1 * height β 0 (amplitude E.p σ) (target e) +
      height β 0 (amplitude E.q σ) (target e) * height β 0 (amplitude E.p σ) e.1) ≤ β * t ^ 2 := hσ
    have h4 := le_of_mul_le_mul_left h3 hβ
    linarith [sq t]

/-- The fixed random data of a phase. -/
theorem Represents.frame (hβ : 0 < β) (ht : LowerTail β E ν) (h : Represents β E ν π D) :
    ∃ (m₂ : ℕ → ℝ) (b B G : ℝ),
      Frame ν.toMeasure (fun q => (2 * β) ^ q) m₂ b B G (conductance β E) D π := by
  obtain ⟨b, B, hb, hB⟩ := h.tail
  obtain ⟨G, hG⟩ := h.gradient
  choose m₂ hm using h.weight
  have ha (q : ℕ) (e : LatticeBond) :
      (fun σ => |D e σ| ^ q) =ᵐ[ν.toMeasure] fun σ => D e σ ^ q := by
    filter_upwards [h.one_le e] with σ hσ
    rw [abs_of_nonneg (by linarith)]
  refine ⟨m₂, b, B, max G 0, elliptic hβ ht, ⟨h.measurable, hb, hB⟩,
    ⟨fun e => ⟨h.measurable_weight e, fun q => (hm q e).1.congr (ha q e).symm,
      fun q => (integral_congr_ae (ha q e)).trans_le (hm q e).2⟩, h.one_le⟩, le_max_right _ _, ?_⟩
  filter_upwards [hG] with σ hσ u
  exact (hσ u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

/-- The potentials of all sources in a class are rough arrays with common bounds. -/
theorem exists_rough (hm : Moments β E ν) (he : Energy β E ν) (L : ℕ) :
    ∃ (m : ℕ → ℝ) (C : ℝ), ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L R Q g →
      Rough ν.toMeasure m C R (bulk β E R Q g) (conductance β E) := by
  choose m hm using hm L
  obtain ⟨C, hC⟩ := he L
  exact ⟨m, C, fun R hR Q g hg => ⟨fun x => ⟨(hm 0 R hR Q g hg x).1,
    fun q => (hm q R hR Q g hg x).2.1, fun q => (hm q R hR Q g hg x).2.2⟩, hC R hR Q g hg⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
