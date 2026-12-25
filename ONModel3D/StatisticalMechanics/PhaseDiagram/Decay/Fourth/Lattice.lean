module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Rotation

/-! Algebra of the lattice forms of summable/average.md: linearity, the
symmetries within and between the two pairs, lattice symmetries, and the
recovery of `a(fg;hk)` from three values of `S`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric rotate)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f f' g h k : Site →₀ ℝ}

theorem field_eq (i : Fin N) (f : Site →₀ ℝ) (σ : SpinConfiguration N) :
    field i f σ = Finsupp.linearCombination ℝ (fun x => (σ x).val i) f := by
  simp only [field,Finsupp.linearCombination_apply,smul_eq_mul]

theorem field_add (i : Fin N) (f g : Site →₀ ℝ) (σ : SpinConfiguration N) :
    field i (f+g) σ = field i f σ + field i g σ := by simp only [field_eq,map_add]

theorem field_smul (i : Fin N) (c : ℝ) (f : Site →₀ ℝ) (σ : SpinConfiguration N) :
    field i (c•f) σ = c * field i f σ := by simp only [field_eq,map_smul,smul_eq_mul]

theorem field_map (i : Fin N) (θ : Site → Site) (f : Site →₀ ℝ) (σ : SpinConfiguration N) :
    field i f (σ ∘ θ) = field i (f.mapDomain θ) σ := by
  rw [field_eq,field_eq,Finsupp.linearCombination_mapDomain]
  rfl

theorem continuous_field (i : Fin N) (f : Site →₀ ℝ) : Continuous (field i f) := by
  unfold field Finsupp.sum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul
    ((EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x)))

theorem field_congr {σ τ : SpinConfiguration N} {A : Set Site} (hA : ∀ x ∈ f.support, x ∈ A)
    (h : Set.EqOn σ τ A) : field i f σ = field i f τ :=
  Finset.sum_congr rfl fun x hx => by simp only [h (hA x hx)]

theorem integrable {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Integrable F ν.toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem green_comm (f g : Site →₀ ℝ) : green i ν f g = green i ν g f := by
  simp only [green,mul_comm]

theorem green_add (f f' g : Site →₀ ℝ) :
    green i ν (f+f') g = green i ν f g + green i ν f' g := by
  simp only [green,field_add,add_mul]
  exact integral_add (integrable ((continuous_field i f).mul (continuous_field i g)))
    (integrable ((continuous_field i f').mul (continuous_field i g)))

theorem green_smul (c : ℝ) (f g : Site →₀ ℝ) :
    green i ν (c•f) g = c * green i ν f g := by
  simp only [green,field_smul,mul_assoc,integral_const_mul]

theorem cross_swap (f g h k : Site →₀ ℝ) : cross i j ν f g h k = cross i j ν g f h k := by
  simp only [cross,green_comm f g,mul_comm (field i f _)]

theorem cross_swap_right (f g h k : Site →₀ ℝ) :
    cross i j ν f g h k = cross i j ν f g k h := by
  simp only [cross,green_comm h k,mul_comm (field j h _)]

theorem cross_add (f f' g h k : Site →₀ ℝ) :
    cross i j ν (f+f') g h k = cross i j ν f g h k + cross i j ν f' g h k := by
  simp only [cross,green_add,field_add,add_mul]
  have hc (u : Site →₀ ℝ) : Integrable
      (fun σ => field i u σ * field i g σ * (field j h σ * field j k σ)) ν.toMeasure :=
    integrable (((continuous_field i u).mul (continuous_field i g)).mul
      ((continuous_field j h).mul (continuous_field j k)))
  rw [integral_add (hc f) (hc f')]
  ring

theorem cross_smul (c : ℝ) (f g h k : Site →₀ ℝ) :
    cross i j ν (c•f) g h k = c * cross i j ν f g h k := by
  simp only [cross,green_smul,field_smul,mul_assoc,integral_const_mul]
  ring

/-- The two components can be exchanged. -/
theorem cross_pair (hs : IsSpinSymmetric ν) (f g h k : Site →₀ ℝ) :
    cross i j ν f g h k = cross i j ν h k f g := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hi (u : Site →₀ ℝ) (σ : SpinConfiguration N) : field i u (rotate U σ) = field j u σ := by
    refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
    change (σ x).val (Equiv.swap i j i) = _
    rw [Equiv.swap_apply_left]
  have hj (u : Site →₀ ℝ) (σ : SpinConfiguration N) : field j u (rotate U σ) = field i u σ := by
    refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
    change (σ x).val (Equiv.swap i j j) = _
    rw [Equiv.swap_apply_right]
  have hr := hs.integral_rotate U (((continuous_field i f).mul (continuous_field i g)).mul
    ((continuous_field j h).mul (continuous_field j k)))
  have e : (∫ σ, field i h σ * field i k σ * (field j f σ * field j g σ) ∂ν.toMeasure) =
      ∫ σ, field i f σ * field i g σ * (field j h σ * field j k σ) ∂ν.toMeasure := by
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) hr
    simp only [Pi.mul_apply,hi,hj]
    ring
  simp only [cross]
  rw [e,mul_comm]

theorem form_swap (hs : IsSpinSymmetric ν) (f g h k : Site →₀ ℝ) :
    form i j ν f g h k = form i j ν g f h k := by
  simp only [form]
  rw [cross_pair hs f h g k,cross_pair hs f k g h,add_comm]

theorem form_swap_right (f g h k : Site →₀ ℝ) : form i j ν f g h k = form i j ν f g k h := by
  simp only [form]
  rw [add_comm]

theorem form_pair (hs : IsSpinSymmetric ν) (f g h k : Site →₀ ℝ) :
    form i j ν f g h k = form i j ν h k f g := by
  simp only [form]
  rw [cross_swap f h g k,cross_swap_right h f g k,cross_pair hs f k g h,
    cross_swap g h f k,cross_swap_right h g f k,add_comm (cross i j ν h f k g),
    cross_pair hs h g k f,cross_swap k f h g,cross_swap_right f k h g,
    cross_pair hs f k g h,cross_swap g h f k,cross_swap_right h g f k,add_comm]

theorem form_add (f f' g h k : Site →₀ ℝ) :
    form i j ν (f+f') g h k = form i j ν f g h k + form i j ν f' g h k := by
  simp only [form,cross_add]
  ring

theorem form_smul (c : ℝ) (f g h k : Site →₀ ℝ) :
    form i j ν (c•f) g h k = c * form i j ν f g h k := by
  simp only [form,cross_smul]
  ring

/-- `a` from `S`. -/
theorem cross_eq (f g h k : Site →₀ ℝ) :
    cross i j ν f g h k =
      form i j ν f h g k + form i j ν f k g h - form i j ν f g h k := by
  simp only [form]
  rw [cross_swap_right f g k h,cross_swap_right f k h g,cross_swap_right f h k g]
  ring

/-- Lattice symmetries act on the windows. -/
theorem form_map {θ : Site → Site}
    (hθ : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (f g h k : Site →₀ ℝ) :
    form i j ν (f.mapDomain θ) (g.mapDomain θ) (h.mapDomain θ) (k.mapDomain θ) =
      form i j ν f g h k := by
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
      (∫ σ, F (σ ∘ θ) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
    rw [← integral_map hθ.aemeasurable hF.aestronglyMeasurable,hθ.map_eq]
  have hg (u v : Site →₀ ℝ) : green i ν (u.mapDomain θ) (v.mapDomain θ) = green i ν u v := by
    simp only [green,← field_map]
    exact hi ((continuous_field i u).mul (continuous_field i v))
  have hc (a b c d : Site →₀ ℝ) : cross i j ν (a.mapDomain θ) (b.mapDomain θ) (c.mapDomain θ)
      (d.mapDomain θ) = cross i j ν a b c d := by
    simp only [cross,hg,← field_map]
    exact congrArg _ (hi (((continuous_field i a).mul (continuous_field i b)).mul
      ((continuous_field j c).mul (continuous_field j d))))
  simp only [form,hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
