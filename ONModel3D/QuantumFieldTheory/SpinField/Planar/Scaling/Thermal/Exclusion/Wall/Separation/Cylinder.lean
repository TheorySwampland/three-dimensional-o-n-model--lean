module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Detector
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Separating two singular magnetic laws to arbitrary accuracy.
Only a finite list of coordinates is used. The final detector has
closed error sets, with slack for weak convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Set
open scoped ENNReal symmDiff

variable {I : Type*} {μ ν : Measure (I → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ε : ℝ}

def select {n : ℕ} (a : Fin n → I) (x : I → ℝ) (j : Fin n) := x (a j)

theorem measurable_select {n : ℕ} (a : Fin n → I) : Measurable (select a) :=
  Measurable.of_eval fun i => measurable_pi_apply (a i)

private theorem finite (h : μ.MutuallySingular ν) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → I) (S : Set (Fin n → ℝ)), MeasurableSet S ∧
      (μ.map (select a)).real S < ε ∧ 1 - ε < (ν.map (select a)).real S := by
  let C := measurableCylinders (fun _ : I => ℝ)
  have hC : ∃ D : Set (Set (I → ℝ)), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨t,ht,hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hC generateFrom_measurableCylinders.symm
    h.measurableSet_nullSet (ENNReal.ofReal_pos.mpr hε)
  have hm := MeasurableSet.of_mem_measurableCylinders ht
  have near (P : Measure (I → ℝ)) [IsFiniteMeasure P] (hP : P ≤ μ + ν) :
      |P.real t - P.real h.nullSet| < ε :=
    (abs_measureReal_sub_le_measureReal_symmDiff hm.nullMeasurableSet
      h.measurableSet_nullSet.nullMeasurableSet).trans_lt
        (ENNReal.toReal_lt_of_lt_ofReal ((hP _).trans_lt hd))
  have hμ := (abs_lt.mp (near μ (fun S => show μ S ≤ μ S + ν S from le_add_right le_rfl))).2
  have hν := (abs_lt.mp (near ν (fun S => show ν S ≤ μ S + ν S from le_add_left le_rfl))).1
  have hz : ν.real h.nullSetᶜ = 0 := by simp [Measure.real]
  rw [probReal_compl_eq_one_sub h.measurableSet_nullSet] at hz
  have h₀ : μ.real h.nullSet = 0 := by simp [Measure.real]
  obtain ⟨s,B,hB,rfl⟩ := (mem_measurableCylinders _).mp ht
  let e := Fintype.equivFin ↥s
  let a : Fin (Fintype.card ↥s) → I := fun j => e.symm j
  let b := fun (y : Fin (Fintype.card ↥s) → ℝ) (j : s) => y (e j)
  have hb : MeasurableSet (b ⁻¹' B) := hB.preimage
    (Measurable.of_eval fun i => measurable_pi_apply (e i))
  have hp : select a ⁻¹' (b ⁻¹' B) = cylinder s B := by
    change (b ∘ select a) ⁻¹' B = s.restrict ⁻¹' B
    have he : b ∘ select a = s.restrict := by
      funext y i
      simp [b,select,a]
    rw [he]
  refine ⟨_,a,_,hb,?_⟩
  rw [map_measureReal_apply (measurable_select a) hb,
    map_measureReal_apply (measurable_select a) hb, hp]
  exact ⟨by linarith,by linarith⟩

/-- The rule is real-valued with a fixed positive Lipschitz bound. -/
structure Rule (n : ℕ) where
  score : (Fin n → ℝ) → ℝ
  L : ℝ
  pos : 0 < L
  range : ∀ x, score x ∈ Icc (0 : ℝ) 1
  lip : ∀ s t, |score s - score t| ≤ L * ‖s - t‖

variable {n : ℕ}

theorem Rule.continuous (D : Rule n) : Continuous D.score := by
  suffices LipschitzWith ⟨D.L,D.pos.le⟩ D.score from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, dist_eq_norm]
  exact D.lip s t

def Rule.low (D : Rule n) := {x | D.score x ≤ 2 / 3}
def Rule.high (D : Rule n) := {x | 1 / 3 ≤ D.score x}

theorem Rule.closed_low (D : Rule n) : IsClosed D.low :=
  isClosed_le D.continuous continuous_const

theorem Rule.closed_high (D : Rule n) : IsClosed D.high :=
  isClosed_le continuous_const D.continuous

private theorem cutoff {K U : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hU : IsOpen U) (hu : K ⊆ U) :
    ∃ D : Rule n, D.high ⊆ U ∧ D.low ⊆ Kᶜ := by
  obtain ⟨r,hr,h⟩ := hK.exists_thickening_subset_open hU hu
  let D : Rule n := {
    score := fun x => thickenedIndicator hr K x
    L := r⁻¹
    pos := by positivity
    range := fun x => ⟨NNReal.coe_nonneg _, thickenedIndicator_le_one hr K x⟩
    lip := by
      intro s t
      have hl := (lipschitzWith_thickenedIndicator hr K).dist_le_mul s t
      rw [NNReal.coe_inv, Real.coe_toNNReal _ hr.le, dist_eq_norm s t] at hl
      rw [← Real.dist_eq]
      exact hl }
  refine ⟨D,fun x hx => h ?_,fun x hx hk => ?_⟩
  · by_contra hp
    have hs : (1 : ℝ) / 3 ≤ (thickenedIndicator hr K x : ℝ) := hx
    rw [thickenedIndicator_zero hr K hp] at hs
    norm_num at hs
  · have hs : (thickenedIndicator hr K x : ℝ) ≤ 2 / 3 := hx
    rw [thickenedIndicator_one hr K hk] at hs
    norm_num at hs

/-- Arbitrarily small absolute errors on both sides for a finite magnetic
table. No countability assumption on the family of readings is used. -/
theorem cylinder_rule (h : μ.MutuallySingular ν) (hε : 0 < ε) (he : ε < 1) :
    ∃ (n : ℕ) (a : Fin n → I) (D : Rule n),
      (μ.map (select a)).real D.high < ε ∧ (ν.map (select a)).real D.low < ε := by
  obtain ⟨n,a,S,hS,hμ,hν⟩ := finite h hε
  obtain ⟨K,hKS,hK,hνK⟩ := hS.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr he.le)
      (measure_ne_top (ν.map (select a)) S)).mpr hν)
  obtain ⟨U,hSU,hU,hμU⟩ := S.exists_isOpen_lt_of_lt _
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (μ.map (select a)) S)).mpr hμ)
  obtain ⟨D,h₁,h₂⟩ := cutoff hK hU (hKS.trans hSU)
  refine ⟨n,a,D,(measureReal_mono h₁).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hμU),
    (measureReal_mono h₂).trans_lt ?_⟩
  rw [probReal_compl_eq_one_sub hK.measurableSet]
  have hk : 1 - ε < (ν.map (select a)).real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr he.le) (measure_ne_top _ _)).mp hνK
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
