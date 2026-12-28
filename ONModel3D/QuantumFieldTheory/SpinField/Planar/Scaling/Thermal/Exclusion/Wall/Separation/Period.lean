module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Torus
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Two compact sets of real readings fit into a single fundamental
domain. A Lipschitz rule on that torus yields a periodic rule on the
original linear readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ} {r ε : ℝ}

theorem dist_reduce (hr : 1 ≤ r) (x y : Fin k → ℝ) :
    dist (reduce r x) (reduce r y) ≤ ‖x - y‖ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  change ‖((x j / r : ℝ) : UnitAddCircle) - ((y j / r : ℝ) : UnitAddCircle)‖ ≤ _
  rw [← AddCircle.coe_sub, ← sub_div]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [norm_div,Real.norm_eq_abs r, abs_of_pos (zero_lt_one.trans_le hr)]
  exact (div_le_self (norm_nonneg _) hr).trans (norm_le_pi_norm (x-y) j)

theorem period {K : Set (Fin k → ℝ)} (hK : IsCompact K) :
    ∃ r : ℝ, 1 ≤ r ∧ InjOn (reduce r) K := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨r,hr,h⟩ := exists_gt (max 1 (2*C)) |>.imp fun _ hr => max_lt_iff.mp hr
  have hpos : 0 < r := zero_lt_one.trans hr
  have hs (x) (hx : x ∈ K) (j : Fin k) : x j / r ∈ Ico (-(1/2)) (-(1/2) + 1 : ℝ) := by
    have ha := abs_le.mp (show |x j| ≤ C from (norm_le_pi_norm x j).trans (hC x hx))
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_lt_iff₀ hpos).mpr (by linarith)⟩
  refine ⟨r,hr.le,fun x hx y hy he => funext fun j => ?_⟩
  exact (div_left_inj₀ hpos.ne').mp
    (AddCircle.injOn_coe_Ico (1 : ℝ) (-(1/2)) (hs x hx j) (hs y hy j) (congrFun he j))

/-- A periodic decision rule with closed error sets in the quotient. -/
theorem periodic {K D : Set (Fin k → ℝ)} (hK : IsCompact K) (hD : IsCompact D)
    (hd : Disjoint K D) :
    ∃ (r : ℝ) (G : Rule k) (S T : Set (Torus k)), IsClosed S ∧ IsClosed T ∧
      G.high = reduce r ⁻¹' S ∧ G.low = reduce r ⁻¹' T ∧
      G.high ⊆ Dᶜ ∧ G.low ⊆ Kᶜ := by
  obtain ⟨r,hr,hinj⟩ := period (hK.union hD)
  let A := reduce r '' K
  let U := (reduce r '' D)ᶜ
  have ha := hK.image (continuous_reduce r)
  have hu : IsOpen U := (hD.image (continuous_reduce r)).isClosed.isOpen_compl
  have hs : A ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp hd hx (hinj (Or.inr hy) (Or.inl hx) he ▸ hy)
  obtain ⟨δ,hδ,ha'⟩ := ha.exists_thickening_subset_open hu hs
  let f := fun z => (thickenedIndicator hδ A z : ℝ)
  have hf : Continuous f := NNReal.continuous_coe.comp (thickenedIndicator hδ A).continuous
  let G : Rule k := {
    score := f ∘ reduce r
    L := δ⁻¹
    pos := by positivity
    range := fun x => ⟨NNReal.coe_nonneg _, thickenedIndicator_le_one hδ A _⟩
    lip := by
      intro x y
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (dist_reduce hr x y) (inv_nonneg.mpr hδ.le))
      rw [← Real.dist_eq]
      have h := (lipschitzWith_thickenedIndicator hδ A).dist_le_mul (reduce r x) (reduce r y)
      rw [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le] at h
      exact h }
  refine ⟨r,G,{z | 1 / 3 ≤ f z},{z | f z ≤ 2 / 3},
    isClosed_le continuous_const hf,isClosed_le hf continuous_const,rfl,rfl,?_,?_⟩
  · intro x hx hD
    have hz : reduce r x ∉ Metric.thickening δ A :=
      fun h => ha' h (mem_image_of_mem _ hD)
    have hh : (1 : ℝ) / 3 ≤ (thickenedIndicator hδ A (reduce r x) : ℝ) := hx
    rw [thickenedIndicator_zero hδ A hz] at hh
    norm_num at hh
  · intro x hx hK
    have hh : (thickenedIndicator hδ A (reduce r x) : ℝ) ≤ 2 / 3 := hx
    rw [thickenedIndicator_one hδ A (mem_image_of_mem _ hK)] at hh
    norm_num at hh

variable {P Q : ι → FiniteMeasure (Fin k → ℝ)}
  {μ ν : FiniteMeasure (Fin k → ℝ)}

theorem WeakPhase.small {S : Set (Torus k)} (h : WeakPhase l P μ) (hs : IsClosed S)
    (he : μ.toMeasure.real (reduce r ⁻¹' S) < ε) :
    ∀ᶠ i in l, (P i).toMeasure.real (reduce r ⁻¹' S) < ε := by
  have hh := FiniteMeasure.limsup_measure_closed_le_of_tendsto (h.torus r) hs
  have hε : (project r μ).toMeasure S < ENNReal.ofReal ε := by
    rw [← map_measureReal_apply (continuous_reduce r).measurable hs.measurableSet] at he
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr he
  filter_upwards [eventually_lt_of_limsup_lt (hh.trans_lt hε)] with i hi
  rw [← map_measureReal_apply (continuous_reduce r).measurable hs.measurableSet]
  exact ENNReal.toReal_lt_of_lt_ofReal hi

private theorem compact_loss [IsProbabilityMeasure μ.toMeasure]
    (he : ε < 1) {E : Set (Fin k → ℝ)} (hE : IsClosed E)
    (h : μ.toMeasure.real E < ε) :
    ∃ D : Set (Fin k → ℝ), IsCompact D ∧ D ⊆ Eᶜ ∧ μ.toMeasure.real Dᶜ < ε := by
  have h₀ := sub_nonneg.mpr he.le
  have hn : 1 - ε < μ.toMeasure.real Eᶜ := by
    rw [probReal_compl_eq_one_sub hE.measurableSet]
    exact sub_lt_sub_left h 1
  obtain ⟨D,hD,hc,hd⟩ := hE.measurableSet.compl.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal h₀ (measure_ne_top μ.toMeasure _)).mpr hn)
  have hl : 1 - ε < μ.toMeasure.real D :=
    (ENNReal.ofReal_lt_iff_lt_toReal h₀ (measure_ne_top _ _)).mp hd
  refine ⟨D,hc,hD,?_⟩
  rw [probReal_compl_eq_one_sub hc.measurableSet]
  linarith

theorem WeakPhase.rule [IsProbabilityMeasure μ.toMeasure] [IsProbabilityMeasure ν.toMeasure]
    (hμ : WeakPhase l P μ) (hν : WeakPhase l Q ν) (he : ε < 1)
    {G : Rule k} (hm : μ.toMeasure.real G.high < ε) (hn : ν.toMeasure.real G.low < ε) :
    ∃ D : Rule k, (∀ᶠ i in l, (P i).toMeasure.real D.high < ε) ∧
      ∀ᶠ i in l, (Q i).toMeasure.real D.low < ε := by
  obtain ⟨D,hD,hd,h₁⟩ := compact_loss he G.closed_high hm
  obtain ⟨K,hK,hk,h₂⟩ := compact_loss he G.closed_low hn
  have hdis : Disjoint K D := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h₃ : ¬ G.score x ≤ 2 / 3 := hk hx
    have h₄ : ¬ 1 / 3 ≤ G.score x := hd hy
    linarith
  obtain ⟨r,F,S,T,hs,ht,e,e',h₃,h₄⟩ := periodic hK hD hdis
  rw [e] at h₃
  rw [e'] at h₄
  refine ⟨F,?_,?_⟩
  · rw [e]
    exact hμ.small hs ((measureReal_mono h₃).trans_lt h₁)
  · rw [e']
    exact hν.small ht ((measureReal_mono h₄).trans_lt h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
