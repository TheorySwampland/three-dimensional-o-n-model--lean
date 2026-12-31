module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Pull

/-! A centered substitution transports a linear operator on formal
tests once it transports that operator on every constant test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis


open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a : ι → MvPowerSeries κ ℝ}


theorem pull_lift (ha : ∀ i, constantCoeff (a i) = 0)
    {A : (ι →₀ ℕ) → E →ₗ[ℝ] F} {B : (κ →₀ ℕ) → E →ₗ[ℝ] F}
    (h : ∀ e, pull a (lift A (embed e)) = lift B (embed e)) (x : Series ι E) :
    pull a (lift A x) = lift B (pull a x) := by
  apply Series.ext
  intro d
  generalize hd : d.degree = k
  induction k using Nat.strong_induction_on generalizing x d with
  | ind k ih =>
    obtain ⟨u,hu⟩ := Series.remainder x
    have he := (sub_eq_iff_eq_add.mp hu)
    rw [he,map_add,map_add,map_add,map_add,map_add,map_add,pull_embed ha,h]
    congr 1
    simp only [map_sum,map_smul,pull_smul ha,subst_X (hasSubst_of_constantCoeff_zero ha)]
    refine sum_congr rfl fun i _ => ?_
    rw [term_smul,term_smul]
    refine sum_congr rfl fun p hp => ?_
    by_cases h₀ : p.1 = 0
    · simp only [h₀,coeff_zero_eq_constantCoeff_apply,ha,zero_smul]
    have hm := congrArg Finsupp.degree (mem_antidiagonal.mp hp)
    rw [map_add,hd] at hm
    have hh := (Finsupp.degree_eq_zero_iff _).not.mpr h₀
    rw [ih p.2.degree (by omega) (u i) p.2 rfl]

theorem pull_constant (a : ι → MvPowerSeries κ ℝ)
    {A : (ι →₀ ℕ) → E →ₗ[ℝ] F} {B : (κ →₀ ℕ) → E →ₗ[ℝ] F}
    (h : ∀ (d : κ →₀ ℕ) e, (∑ n ∈ terms ι d.degree,
      coeff d (n.prod fun i j => a i ^ j) • A n e) = B d e) (e : E) :
    pull a (lift A (embed e)) = lift B (embed e) := by
  apply Series.ext
  intro d
  simp only [term_pull,lift_embed,h]

theorem pull_dual (ha : ∀ i, constantCoeff (a i) = 0)
    {A : (ι →₀ ℕ) → E →ₗ[ℝ] F} {B : (κ →₀ ℕ) → E →ₗ[ℝ] F}
    (h : ∀ (d : κ →₀ ℕ) e, (∑ n ∈ terms ι d.degree,
      coeff d (n.prod fun i j => a i ^ j) • A n e) = B d e)
    (x : Series ι (Dual ℝ F)) :
    pull a (lift (fun n => Dual.transpose (A n)) x) =
      lift (fun d => Dual.transpose (B d)) (pull a x) := by
  refine pull_lift ha (pull_constant a ?_) x
  intro d f
  refine LinearMap.ext fun e => ?_
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Dual.transpose_apply,LinearMap.comp_apply]
  rw [← h d e,map_sum]
  simp only [map_smul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem pull_change (ha : ∀ i, constantCoeff (a i) = 0)
    {b : ι → MvPowerSeries ι ℝ} (hb : ∀ i, constantCoeff (b i) = 0)
    (x : Series ι E) :
    pull a (change b x) = pull (subst a ∘ b) x := by
  apply detected
  intro L
  have h : ∀ i, constantCoeff ((subst a ∘ b) i) = 0 :=
    fun i => constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha (hb i)
  rw [evaluate_pull ha,evaluate_change hb,evaluate_pull h,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hb)
      (hasSubst_of_constantCoeff_zero ha)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
