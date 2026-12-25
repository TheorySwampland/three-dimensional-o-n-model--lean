module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Translations of local observables and the reflected form of one plane,
plateau/spread.md (2). Finite combinations of translations act through the group algebra of
the lattice. An observable lies above a level when it reads finitely many sites there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (scalar_nonneg scalar_sq_le)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {k j : ℤ}
  {F G : SpinConfiguration N → ℝ} {a b : Site}

/-- Finite combinations of translations. -/
abbrev Shifts := AddMonoidAlgebra ℝ Site

/-- The translate of an observable. -/
def shift (a : Site) : (SpinConfiguration N → ℝ) →ₗ[ℝ] (SpinConfiguration N → ℝ) where
  toFun F σ := F fun x => σ (x + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply (a : Site) (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    shift a F σ = F fun x => σ (x + a) := rfl

/-- The action of the combinations of translations. -/
def act : Shifts →ₐ[ℝ] Module.End ℝ (SpinConfiguration N → ℝ) :=
  AddMonoidAlgebra.lift ℝ _ Site
    { toFun := fun a => shift a.toAdd
      map_one' := by
        ext F σ
        simp [shift]
      map_mul' := fun a b => by
        ext F σ
        simp only [toAdd_mul, shift, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
        congr 1
        funext x
        rw [add_comm a.toAdd, add_assoc] }

/-- One translation. -/
def tau (a : Site) : Shifts := .single a 1

theorem tau_add (a b : Site) : tau (a + b) = tau a * tau b := by
  simp [tau, AddMonoidAlgebra.single_mul_single]

theorem tau_zero : tau 0 = 1 := rfl

theorem tau_nsmul (m : ℕ) (a : Site) : tau (m • a) = tau a ^ m := by
  induction m with
  | zero => simp [tau_zero]
  | succ m ih => rw [succ_nsmul, tau_add, ih, pow_succ]

theorem act_tau (a : Site) (F : SpinConfiguration N → ℝ) : act (tau a) F = shift a F := by
  simp [act, tau]

theorem act_mul (c d : Shifts) (F : SpinConfiguration N → ℝ) : act (c * d) F = act c (act d F) := by
  rw [map_mul, mul_apply_eq_comp]

/-- A continuous observable of finitely many sites above a level. -/
structure Above (n : Normal) (k : ℤ) (F : SpinConfiguration N → ℝ) : Prop where
  continuous : Continuous F
  support : ∃ S : Finset Site, DependsOn F S ∧ ∀ x ∈ S, k ≤ n.ht x

theorem Above.mono (h : Above n k F) (hj : j ≤ k) : Above n j F := by
  obtain ⟨S, hS, hk⟩ := h.support
  exact ⟨h.continuous, S, hS, fun x hx => hj.trans (hk x hx)⟩

theorem Above.add (h : Above n k F) (h' : Above n k G) : Above n k (F + G) := by
  classical
  obtain ⟨S, hS, hk⟩ := h.support
  obtain ⟨T, hT, hl⟩ := h'.support
  refine ⟨h.continuous.add h'.continuous, S ∪ T, fun σ τ hs => ?_, fun x hx => ?_⟩
  · exact congrArg₂ (· + ·) (hS fun x hx => hs x (by simp [Finset.mem_coe.mp hx]))
      (hT fun x hx => hs x (by simp [Finset.mem_coe.mp hx]))
  · exact (Finset.mem_union.mp hx).elim (hk x) (hl x)

theorem Above.smul (h : Above n k F) (t : ℝ) : Above n k (t • F) := by
  obtain ⟨S, hS, hk⟩ := h.support
  exact ⟨h.continuous.const_smul t, S, fun σ τ hs => congrArg (t * ·) (hS hs), hk⟩

theorem Above.shift (h : Above n k F) (a : Site) : Above n (k + n.ht a) (shift a F) := by
  classical
  obtain ⟨S, hS, hk⟩ := h.support
  refine ⟨h.continuous.comp (continuous_pi fun x => continuous_apply (x + a)), S.image (· + a),
    fun σ τ hs => hS fun x hx => hs (x + a) ?_, fun x hx => ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [map_add]
    exact add_le_add_left (hk y hy) _

theorem Above.local (h : Above n k F) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ∃ S : Finset Site, IsLocalL2 ν.toMeasure S F ∧ (S : Set Site) ⊆ {x | k ≤ n.ht x} := by
  obtain ⟨S, hS, hk⟩ := h.support
  exact ⟨S, ⟨h.continuous.measurable,
    h.continuous.memLp_of_hasCompactSupport (.of_compactSpace _), hS⟩, hk⟩

/-- The reflected form of the plane at level `k`. -/
def form (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (F G : SpinConfiguration N → ℝ) : ℝ := ∫ σ, F σ * G (σ ∘ n.mirror k) ∂ν.toMeasure

theorem continuous_mirror (hF : Continuous F) (n : Normal) (k : ℤ) :
    Continuous fun σ : SpinConfiguration N => F (σ ∘ n.mirror k) :=
  hF.comp (continuous_pi fun x => continuous_apply (n.mirror k x))

theorem integrable_form (hF : Continuous F) (hG : Continuous G) :
    Integrable (fun σ => F σ * G (σ ∘ n.mirror k)) ν.toMeasure :=
  (hF.mul (continuous_mirror hG n k)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_preserving {T : SpinConfiguration N → SpinConfiguration N}
    (hT : MeasurePreserving T ν.toMeasure ν.toMeasure) (hF : Continuous F) :
    ∫ σ, F (T σ) ∂ν.toMeasure = ∫ σ, F σ ∂ν.toMeasure := by
  rw [← integral_map hT.aemeasurable, hT.map_eq]
  rw [hT.map_eq]
  exact hF.aestronglyMeasurable

theorem comp_mirror (n : Normal) (k : ℤ) (σ : SpinConfiguration N) :
    (σ ∘ n.mirror k) ∘ n.mirror k = σ :=
  funext fun x => congrArg σ (n.mirror_involutive k x)

theorem form_comm (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hG : Continuous G) : form ν n k F G = form ν n k G F := by
  have h := integral_preserving (n.mirror_preserving hr k) (F := fun σ => F σ * G (σ ∘ n.mirror k))
    (hF.mul (continuous_mirror hG n k))
  rw [form, ← h, form]
  exact integral_congr_ae (.of_forall fun σ => by
    beta_reduce
    rw [comp_mirror, mul_comm])

theorem form_add_left {F' : SpinConfiguration N → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hG : Continuous G) : form ν n k (F + F') G = form ν n k F G + form ν n k F' G := by
  rw [form, form, form, ← integral_add (integrable_form hF hG) (integrable_form hF' hG)]
  exact integral_congr_ae (.of_forall fun σ => add_mul _ _ _)

theorem form_smul_left (t : ℝ) (F G : SpinConfiguration N → ℝ) :
    form ν n k (t • F) G = t * form ν n k F G := by
  rw [form, form, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => mul_assoc _ _ _)

/-- The adjoint of a translation. -/
def turn (n : Normal) (a : Site) : Site := n.ht a • n.v - a

theorem stationary (hr : IsReflectionPositiveState ν.toMeasure) (a : Site) :
    MeasurePreserving (fun σ : SpinConfiguration N => fun x => σ (x + a)) ν.toMeasure ν.toMeasure := by
  have h := hr.stationary a
  have he : (fun σ : SpinConfiguration N => fun x => σ (x + a)) =
      QFTInfra.LatticeMaximalCorrelation.translate a :=
    funext fun σ => funext fun x => congrArg σ (add_comm x a)
  rwa [he]

theorem form_shift_left (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hG : Continuous G) (a : Site) :
    form ν n k (shift a F) G = form ν n k F (shift (turn n a) G) := by
  have hc : Continuous fun σ : SpinConfiguration N => F σ * shift (turn n a) G (σ ∘ n.mirror k) :=
    hF.mul (continuous_mirror (hG.comp (continuous_pi fun x => continuous_apply (x + turn n a))) n k)
  rw [form, form, ← integral_preserving (stationary hr a) hc]
  refine integral_congr_ae (.of_forall fun σ => congrArg (F _ * ·) (congrArg G ?_))
  funext x
  simp only [Function.comp_apply, Normal.mirror, turn, map_sub, map_add, map_zsmul, n.ht_v]
  congr 1
  simp only [smul_eq_mul]
  module

theorem form_shift (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F) (a : Site) :
    form ν n k (shift a F) (shift a F) = form ν n (k - n.ht a) F F := by
  rw [form, form, ← integral_preserving (stationary hr a)
    (F := fun σ => F σ * F (σ ∘ n.mirror (k - n.ht a))) (hF.mul (continuous_mirror hF n _))]
  refine integral_congr_ae (.of_forall fun σ => congrArg (F _ * ·) (congrArg F ?_))
  funext x
  simp only [Function.comp_apply, Normal.mirror, map_add]
  congr 1
  module

theorem form_nonneg (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n k F) :
    0 ≤ form ν n k F F := by
  obtain ⟨S, hS, hk⟩ := h.local ν
  exact scalar_nonneg hr n S.finite_toSet (.inr hk) hS

theorem form_sq_le (hr : IsReflectionPositiveState ν.toMeasure) (hF : Above n k F)
    (hG : Above n k G) : form ν n k F G ^ 2 ≤ form ν n k F F * form ν n k G G := by
  have h (t : ℝ) : 0 ≤ form ν n k F F * (t * t) + 2 * form ν n k F G * t + form ν n k G G := by
    have h1 := form_nonneg hr ((hF.smul t).add hG)
    have c1 := hF.continuous.const_smul t
    have c2 := c1.add hG.continuous
    rw [form_add_left c1 hG.continuous c2, form_smul_left, form_comm hr hF.continuous c2,
      form_comm hr hG.continuous c2, form_add_left c1 hG.continuous hF.continuous,
      form_add_left c1 hG.continuous hG.continuous, form_smul_left, form_smul_left,
      form_comm hr hG.continuous hF.continuous] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

/-- The reflected square decreases when the plane moves away. -/
theorem form_mono (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n j F) (hk : k ≤ j) :
    form ν n k F F ≤ form ν n j F F := by
  obtain ⟨S, hS, hs⟩ := h.local ν
  have h0 := form_nonneg hr (h.mono hk)
  have h1 := form_nonneg hr h
  have hm : Set.MapsTo (n.mirror k) S {x | n.ht x ≤ k} := fun x hx => by
    have : j ≤ n.ht x := hs hx
    change n.ht (n.mirror k x) ≤ k
    rw [n.ht_mirror]
    omega
  have h2 := scalar_sq_le hr n hk (S.finite_toSet.image _) hm.image_subset S.finite_toSet hs
    (hS.pullback (n.mirror_preserving hr k)) hS
  have e1 : ∫ σ, F (σ ∘ n.mirror k) * F σ ∂ν.toMeasure = form ν n k F F :=
    integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  simp only [comp_mirror] at h2
  rw [e1] at h2
  change _ ≤ form ν n k F F * form ν n j F F at h2
  rcases h0.eq_or_lt with h3 | h3
  · rwa [← h3]
  · exact le_of_mul_le_mul_left (by rwa [← sq]) h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
