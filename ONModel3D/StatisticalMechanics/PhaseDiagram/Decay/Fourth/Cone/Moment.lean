module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Lattice
public import Mathlib.Topology.ContinuousMap.Algebra

/-! The mean of a state on the algebra of continuous observables, and the
moments of two orthogonal components under the reflections of their plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric rotate)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The continuous observables. -/
abbrev Observable (N : ℕ+) := C(SpinConfiguration N, ℝ)

/-- One component summed against a window, as an observable. -/
def leg (i : Fin N) : (Site →₀ ℝ) →ₗ[ℝ] Observable N where
  toFun f := ⟨field i f,continuous_field i f⟩
  map_add' f g := ContinuousMap.ext (field_add i f g)
  map_smul' c f := ContinuousMap.ext (field_smul i c f)

@[simp] theorem leg_apply (i : Fin N) (f : Site →₀ ℝ) (σ : SpinConfiguration N) :
    leg i f σ = field i f σ := rfl

/-- The mean of an observable. -/
def average (ν : ProbabilityMeasure (SpinConfiguration N)) : Observable N →ₗ[ℝ] ℝ where
  toFun F := ∫ σ, F σ ∂ν.toMeasure
  map_add' F G := integral_add (integrable F.continuous) (integrable G.continuous)
  map_smul' c _ := integral_const_mul c _

theorem average_apply (F : Observable N) : average ν F = ∫ σ, F σ ∂ν.toMeasure := rfl

theorem green_average (i : Fin N) (f g : Site →₀ ℝ) :
    green i ν f g = average ν (leg i f * leg i g) := rfl

theorem cross_average (i j : Fin N) (f g h k : Site →₀ ℝ) :
    cross i j ν f g h k = green i ν f g * green i ν h k -
      average ν (leg i f * leg i g * (leg j h * leg j k)) := rfl

theorem continuous_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    Continuous (rotate (N := N) U) :=
  continuous_pi fun x => Continuous.subtype_mk
    (U.continuous.comp (continuous_subtypeVal.comp (continuous_apply x))) _

/-- The reflection of the plane of two components along the vector `(a,b)`. -/
theorem exists_mirror (hs : IsSpinSymmetric ν) (hij : i ≠ j) {a b p q : ℝ}
    (hc : 0 < a^2+b^2) (hp : p * (a^2+b^2) = b^2-a^2) (hq : q * (a^2+b^2) = -(2*a*b)) :
    ∃ R : Observable N →ₐ[ℝ] Observable N, (∀ F, average ν (R F) = average ν F) ∧
      (∀ f, R (leg i f) = p • leg i f + q • leg j f) ∧
      ∀ f, R (leg j f) = q • leg i f - p • leg j f := by
  let v : SpinSpace N := EuclideanSpace.single i a + EuclideanSpace.single j b
  let U := (ℝ ∙ v)ᗮ.reflection
  have hi : v i = a := by simp [v,hij]
  have hj : v j = b := by simp [v,hij.symm]
  have hv (w : SpinSpace N) : ⟪v,w⟫_ℝ = a * w i + b * w j := by
    simp [v,inner_add_left,EuclideanSpace.inner_single_left]
  have hn : ‖v‖^2 = a^2+b^2 := by
    rw [← real_inner_self_eq_norm_sq,hv,hi,hj]; ring
  have hU (w : SpinSpace N) : U w = w - (2 * ((a * w i + b * w j) / (a^2+b^2))) • v := by
    simp only [U]
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,hv,
      RCLike.ofReal_real_eq_id,id_eq,hn,neg_sub,two_smul,two_mul,add_smul]
  have e1 : p = (b^2-a^2)/(a^2+b^2) := (eq_div_iff hc.ne').mpr hp
  have e2 : q = -(2*a*b)/(a^2+b^2) := (eq_div_iff hc.ne').mpr hq
  have hUi (w : SpinSpace N) : U w i = p * w i + q * w j := by
    rw [hU,PiLp.sub_apply,PiLp.smul_apply,hi,smul_eq_mul,e1,e2]
    field_simp
    ring
  have hUj (w : SpinSpace N) : U w j = q * w i - p * w j := by
    rw [hU,PiLp.sub_apply,PiLp.smul_apply,hj,smul_eq_mul,e1,e2]
    field_simp
    ring
  refine ⟨ContinuousMap.compRightAlgHom ℝ ℝ ⟨rotate U,continuous_rotate U⟩,fun F => ?_,
    fun f => ContinuousMap.ext fun σ => ?_,fun f => ContinuousMap.ext fun σ => ?_⟩
  · exact hs.integral_rotate U F.continuous
  · change field i f (rotate U σ) = p * field i f σ + q * field j f σ
    simp only [field,Finsupp.sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (rotate U σ x).val i = p * (σ x).val i + q * (σ x).val j from hUi _]
    ring
  · change field j f (rotate U σ) = q * field i f σ - p * field j f σ
    simp only [field,Finsupp.sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (rotate U σ x).val j = q * (σ x).val i - p * (σ x).val j from hUj _]
    ring

section
variable (hs : IsSpinSymmetric ν) (hij : i ≠ j)
include hs hij

/-- The reflection of the second component. -/
theorem exists_flip : ∃ R : Observable N →ₐ[ℝ] Observable N,
    (∀ F, average ν (R F) = average ν F) ∧ (∀ f, R (leg i f) = leg i f) ∧
      ∀ f, R (leg j f) = -leg j f := by
  simpa using exists_mirror (a := 0) (b := 1) (p := 1) (q := 0) hs hij (by norm_num)
    (by norm_num) (by norm_num)

/-- The exchange of the two components. -/
theorem exists_exchange : ∃ R : Observable N →ₐ[ℝ] Observable N,
    (∀ F, average ν (R F) = average ν F) ∧ (∀ f, R (leg i f) = leg j f) ∧
      ∀ f, R (leg j f) = leg i f := by
  simpa using exists_mirror (a := 1) (b := -1) (p := 0) (q := 1) hs hij (by norm_num)
    (by norm_num) (by norm_num)

theorem two_zero (f g : Site →₀ ℝ) : average ν (leg i f * leg j g) = 0 := by
  obtain ⟨R,hR,hx,hy⟩ := exists_flip hs hij
  have := hR (leg i f * leg j g)
  rw [map_mul,hx,hy,mul_neg,map_neg] at this
  linarith

theorem two_eq (f g : Site →₀ ℝ) : average ν (leg j f * leg j g) = green i ν f g := by
  obtain ⟨R,hR,hx,_⟩ := exists_exchange hs hij
  rw [green_average,← hR (leg i f * leg i g),map_mul R,hx,hx]

theorem four_pair (f g h k : Site →₀ ℝ) :
    average ν (leg i f * leg i g * (leg j h * leg j k)) =
      average ν (leg i h * leg i k * (leg j f * leg j g)) := by
  obtain ⟨R,hR,hx,hy⟩ := exists_exchange hs hij
  rw [← hR]
  simp only [map_mul,hx,hy]
  rw [mul_comm]

theorem four_one (f g h k : Site →₀ ℝ) :
    average ν (leg i f * leg i g * (leg i h * leg j k)) = 0 := by
  obtain ⟨R,hR,hx,hy⟩ := exists_flip hs hij
  have := hR (leg i f * leg i g * (leg i h * leg j k))
  simp only [map_mul,hx,hy,mul_neg,map_neg] at this
  linarith

theorem four_three (f g h k : Site →₀ ℝ) :
    average ν (leg i f * leg j g * (leg j h * leg j k)) = 0 := by
  obtain ⟨R,hR,hx,hy⟩ := exists_flip hs hij
  have := hR (leg i f * leg j g * (leg j h * leg j k))
  simp only [map_mul,hx,hy,mul_neg,neg_mul,neg_neg,map_neg] at this
  linarith

theorem four_other (f g h k : Site →₀ ℝ) :
    average ν (leg j f * leg j g * (leg j h * leg j k)) =
      average ν (leg i f * leg i g * (leg i h * leg i k)) := by
  obtain ⟨R,hR,hx,_⟩ := exists_exchange hs hij
  rw [← hR (leg i f * leg i g * (leg i h * leg i k))]
  simp only [map_mul,hx]

/-- The fourth moment of one component is the sum over the three pairings of the
moments of two components. -/
theorem four_same (f g h k : Site →₀ ℝ) :
    average ν (leg i f * leg i g * (leg i h * leg i k)) =
      average ν (leg i f * leg i g * (leg j h * leg j k)) +
      average ν (leg i f * leg i h * (leg j g * leg j k)) +
      average ν (leg i f * leg i k * (leg j g * leg j h)) := by
  obtain ⟨R,hR,hx,_⟩ := exists_mirror (a := 1) (b := -2) (p := 3/5) (q := 4/5) hs hij
    (by norm_num) (by norm_num) (by norm_num)
  have h0 := hR (leg i f * leg i g * (leg i h * leg i k))
  simp only [map_mul,hx] at h0
  have he : ((3/5:ℝ) • leg i f + (4/5:ℝ) • leg j f) * ((3/5:ℝ) • leg i g + (4/5:ℝ) • leg j g) *
      (((3/5:ℝ) • leg i h + (4/5:ℝ) • leg j h) * ((3/5:ℝ) • leg i k + (4/5:ℝ) • leg j k)) =
      (81/625:ℝ) • (leg i f * leg i g * (leg i h * leg i k)) +
      (256/625:ℝ) • (leg j f * leg j g * (leg j h * leg j k)) +
      (144/625:ℝ) • (leg i f * leg i g * (leg j h * leg j k) +
        leg i f * leg i h * (leg j g * leg j k) + leg i f * leg i k * (leg j g * leg j h) +
        leg i h * leg i k * (leg j f * leg j g) + leg i g * leg i k * (leg j f * leg j h) +
        leg i g * leg i h * (leg j f * leg j k)) +
      (108/625:ℝ) • (leg i f * leg i g * (leg i h * leg j k) +
        leg i f * leg i g * (leg i k * leg j h) + leg i f * leg i h * (leg i k * leg j g) +
        leg i g * leg i h * (leg i k * leg j f)) +
      (192/625:ℝ) • (leg i f * leg j g * (leg j h * leg j k) +
        leg i g * leg j f * (leg j h * leg j k) + leg i h * leg j f * (leg j g * leg j k) +
        leg i k * leg j f * (leg j g * leg j h)) := by
    ext σ
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [he] at h0
  simp only [map_add,map_smul,smul_eq_mul,four_one hs hij,four_three hs hij,four_other hs hij] at h0
  rw [four_pair hs hij h k f g,four_pair hs hij g k f h,four_pair hs hij g h f k] at h0
  linarith

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
