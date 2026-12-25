module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Ray
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Split

/-! The mass of one bridge, its mass in a field, the centering and the signal,
contact.md (3) and plateau/score.md (1), read on the finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}

variable (hN : 2 ≤ N.val) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {i j : Fin N}
  (hij : i ≠ j) (S B : Finset I) {f : I → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ)

/-- The weight of the graph in the field as a table. -/
abbrev load (i : Fin N) (f : I → ℝ) : Table I :=
  field (graph u v J hJ) (within S f) (along i t) hN

include hN in
theorem tiltMass_eq : tiltMass (gibbs (N := N) (exchange u v J)) i S f t =
    weight (graph u v J hJ) i S f t 1 / weight (graph u v J hJ) i S f 0 1 := by
  have h := corr_value u v J hJ i S f
    (fun ξ => Complex.exp (lin (within S f) (along i t) ξ))
  have h1 : value (graph u v J hJ) (fun ξ : Field I N => Complex.exp (lin (within S f) (along i t) ξ))
      1 = (weight (graph u v J hJ) i S f t 1 : ℂ) := by
    rw [← weight_field hN _ i S f t inside_one, field, state, tab_apply _ inside_one]
    exact congrArg (fun G => value _ G 1) (funext fun ξ => by simp only [mono, pow_zero, one_mul])
  rw [h1] at h
  simp only [lin_along, ← Complex.ofReal_exp] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

include hN in
/-- A Gibbs correlation in the field as a value on the unit table. -/
theorem corr_ratio (G : Field I N → ℂ) :
    corr (gibbs (N := N) (exchange u v J)) (fun σ => G fun x => (σ x).val) /
        tiltMass (gibbs (N := N) (exchange u v J)) i S f t =
      (value (graph u v J hJ) G 1).re / weight (graph u v J hJ) i S f t 1 := by
  have h0 := (weight_one_pos (graph u v J hJ) i S f 0).ne'
  have ht := (weight_one_pos (graph u v J hJ) i S f t).ne'
  rw [corr, corr_value u v J hJ i S f, tiltMass_eq hN u v hJ S t, Complex.div_ofReal_re]
  field_simp

include hij in
theorem charged_eq (l : ℕ) (x : I) : charged (gibbs (N := N) (exchange u v J)) i j S f l t x =
    (t / √2) ^ l * (mass (load hN u v hJ S t i f)
      (link (graph u v J hJ) (pt x) (within S f) ^ l)).re / weight (graph u v J hJ) i S f t 1 := by
  have h := corr_ratio hN u v hJ (i := i) S (f := f) t
    (mono (pt x) 0 (within S f) (ray i j) 0 (along i t) l 0)
  have e1 : (fun σ : I → Spin N => mono (pt x) 0 (within S f) (ray i j) 0 (along i t) l 0
      fun y => (σ y).val) = fun σ => coord i j (σ x) ^ l *
        (Real.exp (t * √2 * part i S f σ) : ℂ) := by
    funext σ
    rw [mono, lin_ray, sum_pt, lin_along, pow_zero, mul_one, ← Complex.ofReal_exp]
    rfl
  rw [e1] at h
  rw [charged, h]
  have e2 := congrArg (fun F : Table I => F.val 1)
    (state_ray hN (graph u v J hJ) (pt x) 0 0 (within S f) (along i t) hij (ray_along hij t) l)
  rw [state, tab_apply _ inside_one] at e2
  rw [e2]
  change (((t / √2 : ℝ) : ℂ) ^ l * mass (load hN u v hJ S t i f)
    (link (graph u v J hJ) (pt x) (within S f) ^ l)).re / _ = _
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

include hij in
theorem level_mass : level (gibbs (N := N) (exchange u v J)) i j S f =
    (mass (load hN u v hJ S 0 i f)
      (link (graph u v J hJ) (within S f) (within S f))).re / weight (graph u v J hJ) i S f 0 1 := by
  let g := graph u v J hJ
  have h0 : along i 0 = (0 : Fin N → ℂ) := by simp [along]
  have h1 : tiltMass (gibbs (N := N) (exchange u v J)) i S f 0 = 1 := by
    rw [tiltMass_eq hN u v hJ S 0, div_self (weight_one_pos _ _ _ _ _).ne']
  have h := corr_ratio hN u v hJ (i := i) S (f := f) 0
    (mono (within S f) (within S f) (within S f) (ray i j) (bar i j) (along i 0) 1 1)
  have e1 : (fun σ : I → Spin N => mono (within S f) (within S f) (within S f) (ray i j) (bar i j)
      (along i 0) 1 1 fun y => (σ y).val) = fun σ => wave i j S f σ * conj (wave i j S f σ) := by
    funext σ
    rw [mono, lin_ray, lin_bar, sum_within, pow_one, pow_one, h0]
    simp [lin, wave]
  rw [e1, h1, div_one] at h
  rw [level, h]
  have e2 := congrArg (fun F : Table I => F.val 1) (state_succ g (within S f) (within S f)
    (within S f) (ray i j) (bar i j) (along i 0) 0 1 hN)
  rw [zero_add, dot_ray_bar hij, ray_along hij, Nat.sub_self, field_eq] at e2
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_smul, zero_add, zero_div, Complex.ofReal_zero,
    add_zero, Nat.cast_one, mul_one, one_div, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] at e2
  rw [state, tab_apply _ inside_one] at e2
  rw [e2]
  rfl

theorem ratio_zero (g : Bridge.Graph I E) (i : Fin N) (f : I → ℝ) :
    ∀ᵐ q ∂bridge g i S f, ratio g i S f 0 q = 1 := by
  refine (ae_finsetSum_measure_iff.mpr fun a _ => ae_finsetSum_measure_iff.mpr fun b _ => ?_)
  refine Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le
    ((Slot.trace_pos g a b).mono fun q hq => ?_)) _
  rw [ratio, div_self (Slot.weight_pos g i S f 0 hq).ne', div_self (weight_one_pos g i S f 0).ne',
    div_one]

include hN hij hf in
/-- The mass of one bridge. -/
theorem bridge_one : ∫ _q, (1 : ℝ) ∂bridge (N := N) (graph u v J hJ) i S f =
    level (gibbs (N := N) (exchange u v J)) i j S f := by
  have h := bridge_mass hN (graph u v J hJ) i S hf 0 (ψ := fun _ => 1) measurable_const (K := 1)
    (fun q _ => by simp) (load hN u v hJ S 0 i f) (fun q _ => by simp)
  have e : ∫ _q, (1 : ℝ) ∂bridge (N := N) (graph u v J hJ) i S f =
      ∫ q, 1 * ratio (graph u v J hJ) i S f 0 q ∂bridge (graph u v J hJ) i S f :=
    integral_congr_ae ((ratio_zero S (graph u v J hJ) i f).mono fun q hq => by simp only [hq, mul_one])
  rw [e, level_mass hN u v hJ hij S, ← Complex.ofReal_re (∫ q, 1 * ratio (graph u v J hJ) i S f 0 q
    ∂bridge (graph u v J hJ) i S f), h, Complex.div_ofReal_re]

theorem link_window (g : Bridge.Graph I E) (φ ψ : I → ℝ) :
    link g φ ψ = ∑ a, (φ a : ℂ) • link g (pt a) ψ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [link_pt_left, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_smul]

include hN hij hf in
/-- The mass of one bridge in a field. -/
theorem bridge_field (ht : 0 < t) :
    ∫ q, ratio (graph u v J hJ) i S f t q ∂bridge (graph u v J hJ) i S f =
      ∑ x ∈ S, f x * ((t / √2)⁻¹ * charged (gibbs (N := N) (exchange u v J)) i j S f 1 t x) := by
  have h := bridge_mass hN (graph u v J hJ) i S hf t (ψ := fun _ => 1) measurable_const (K := 1)
    (fun q _ => by simp) (load hN u v hJ S t i f) (fun q _ => by simp)
  simp only [one_mul] at h
  have h2 : (t / √2) ≠ 0 := by positivity
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.div_ofReal_re, link_window, map_sum, Complex.re_sum] at hr
  rw [hr, Finset.sum_div]
  have e (x : I) : (mass (load hN u v hJ S t i f) (((within S f x : ℝ) : ℂ) •
      link (graph u v J hJ) (pt x) (within S f))).re / weight (graph u v J hJ) i S f t 1 =
      if x ∈ S then f x * ((t / √2)⁻¹ *
        charged (gibbs (N := N) (exchange u v J)) i j S f 1 t x) else 0 := by
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, charged_eq hN u v hJ hij, pow_one, pow_one,
      within]
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
