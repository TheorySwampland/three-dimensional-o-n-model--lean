module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
public import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import UniqueCFT.Analysis.Modular.Generation.Motion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The relative entropies on an algebra and on its commutant differ by the
expected modular logarithm of the reference vector. The two cocycles that
relate the four copies are close to one in the state up to the square root
of the time, so their product is differentiated term by term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open ContinuousLinearMap Filter MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (gap entropy hasDerivAt_motion)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped InnerProductSpace Topology

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {ψ Ω : H}

private theorem lift {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : StandardSubspace E} {R : StandardSubspace F} {A : E →L[ℂ] F}
    (hA : ∀ x ∈ P.toClosedSubmodule, A x ∈ R.toClosedSubmodule) {x y : E}
    (hg : Graph P x y) : Graph R (A x) (A y) := by
  obtain ⟨v,hv,he⟩ := mem_mulI_iff.mp hg.2
  refine ⟨by rw [← map_add]; exact hA _ hg.1,
    mem_mulI_iff.mpr ⟨A v,hA v hv,?_⟩⟩
  rw [← map_sub, he, map_smul]

/-- A product of two factors close to one is differentiated term by term. -/
private theorem product_deriv {f g k : ℝ → ℂ} {a b : ℂ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (ha : a.re = 0) (hb : b.re = 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1)
    (hk : ∀ t, ‖k t - f t - g t + 1‖ ≤ (1 - (f t).re) + (1 - (g t).re)) :
    HasDerivAt k (a+b) 0 := by
  let r (t : ℝ) := k t - f t - g t + 1
  let m (t : ℝ) := (1 - (f t).re) + (1 - (g t).re)
  have hm : HasDerivAt m 0 0 := by
    have h₁ := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hf).const_sub 1).add
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hg).const_sub 1)
    simp only [Complex.reCLM_apply, ha, hb, neg_zero, add_zero] at h₁
    exact h₁
  have hm₀ : m 0 = 0 := by
    dsimp only [m]
    rw [hf₀, hg₀, Complex.one_re, sub_self, add_zero]
  have hr₀ : r 0 = 0 := norm_le_zero_iff.mp ((hk 0).trans_eq hm₀)
  have hr : HasDerivAt r 0 0 := by
    rw [hasDerivAt_iff_isLittleO] at hm ⊢
    simp only [hr₀, hm₀, smul_zero, sub_zero] at hm ⊢
    exact (Asymptotics.IsBigO.of_bound 1 (.of_forall fun t => by
      rw [one_mul]
      exact (hk t).trans (le_abs_self _))).trans_isLittleO hm
  have he : k = fun t => r t + (f t + g t) - 1 := funext fun t => by
    dsimp only [r]
    ring
  rw [he]
  have hs := (hr.add (hf.add hg)).sub_const 1
  rw [zero_add] at hs
  exact hs

namespace Slot

variable (S : Slot H K) (h : Regular M ψ Ω)

theorem part_inner (i k : Fin 2) (t : ℝ) (x y : H) :
    ⟪S.part h i k t x, S.part h i k t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hp := S.put_inner i k i k (S.part h i k t x) (S.part h i k t y)
  rw [ite_eq_left ⟨rfl,rfl⟩] at hp
  rw [← hp, ← S.flow_put h, ← S.flow_put h, LinearIsometryEquiv.inner_map_map, S.put_inner,
    ite_eq_left ⟨rfl,rfl⟩]

theorem part_neg (i k : Fin 2) (t : ℝ) (x : H) : S.part h i k t (S.part h i k (-t) x) = x := by
  have hf : S.flow h t (S.flow h (-t) (S.put i k x)) = S.put i k x := by
    change (unitary (S.space h) t * unitary (S.space h) (-t)) (S.put i k x) = _
    rw [← unitary_add, add_neg_cancel, unitary_zero]
    rfl
  rw [S.flow_put h, S.flow_put h] at hf
  have ha := congrArg (adjoint (S.put i k)) hf
  rwa [S.take_put, S.take_put, ite_eq_left ⟨rfl,rfl⟩, ite_eq_left ⟨rfl,rfl⟩] at ha

/-- The first vector is fixed in its own copy. -/
theorem part_first (t : ℝ) : S.part h 0 0 t ψ = ψ := by
  have hf := S.flow_pair h t
  rw [pair, map_add, S.flow_put h, S.flow_put h] at hf
  have ha := congrArg (adjoint (S.put 0 0)) hf
  simpa [S.take_put] using ha

/-- The last copy carries the modular group of the second vector. -/
theorem part_last (t : ℝ) (x : H) :
    S.part h 1 1 t x = motion (standard h.last h.last') t x := by
  have hp : ∀ x ∈ localSpace M Ω, S.put 1 1 x ∈ localSpace (S.rows M) (S.pair ψ Ω) := by
    intro x hx
    refine closure_minimal ?_ ((localSpace (S.rows M) (S.pair ψ Ω)).isClosed.preimage
      (S.put 1 1).continuous) hx
    rintro _ ⟨X,hX,ha,rfl⟩
    have hs : IsSelfAdjoint (S.left 1 1 X : K →L[ℂ] K) := by
      rw [IsSelfAdjoint, S.star_left, ha.star_eq]
    have hm := selfAdjoint_mem (S.left_mem hX 1 1) hs (S.pair ψ Ω)
    rwa [S.left_pair] at hm
  have ht : ∀ z ∈ localSpace (S.rows M) (S.pair ψ Ω), (adjoint (S.put 1 1) z : H) ∈ localSpace M Ω := by
    intro z hz
    refine closure_minimal ?_ ((localSpace M Ω).isClosed.preimage
      (adjoint (S.put 1 1)).continuous) hz
    rintro _ ⟨T,hT,ha,rfl⟩
    have he : adjoint (S.put 1 1) (T (S.pair ψ Ω)) = S.entry T 1 1 Ω := by
      rw [pair, map_add, S.entry_put hT, S.entry_put hT]
      simp [Fin.sum_univ_two, S.take_put]
    have hs : IsSelfAdjoint (S.entry T 1 1) := by
      have hT' : adjoint T = T := ha
      rw [IsSelfAdjoint, star_eq_adjoint]
      simp only [entry, adjoint_comp, adjoint_adjoint, comp_assoc, hT']
    change (adjoint (S.put 1 1) (T (S.pair ψ Ω)) : H) ∈ localSpace M Ω
    rw [he]
    exact selfAdjoint_mem (S.entry_mem hT 1 1) hs Ω
  have hm := motion_of_graph_pair (standard h.last h.last') (S.space h) (S.put 1 1) (S.put 1 1)
    (fun _ _ => lift hp) (fun _ _ => lift ht) t x
  change _ = S.flow h t (S.put 1 1 x) at hm
  rw [S.flow_put h] at hm
  have ha := congrArg (adjoint (S.put 1 1)) hm
  rw [S.take_put, S.take_put, ite_eq_left ⟨rfl,rfl⟩, ite_eq_left ⟨rfl,rfl⟩] at ha
  exact ha.symm

/-- The matrix element of the modular group is a product of two cocycles. -/
theorem split (hψ : ‖ψ‖ = 1) (t : ℝ) :
    ∃ v : H, ‖v‖ = 1 ∧ ⟪v, ψ⟫_ℂ = ⟪ψ, S.part h 0 1 t ψ⟫_ℂ ∧
      ⟪ψ, S.part h 1 1 t ψ⟫_ℂ = ⟪v - ψ, S.part h 1 0 t ψ - ψ⟫_ℂ +
        ⟪ψ, S.part h 0 1 t ψ⟫_ℂ + ⟪ψ, S.part h 1 0 t ψ⟫_ℂ - 1 := by
  obtain ⟨w,_,hw⟩ := S.exists_cocycle' h t
  have hx (x : H) : w x = S.part h 0 0 t (S.part h 0 1 (-t) x) := by
    rw [hw, S.part_neg h]
  have hi (x y : H) : ⟪w x, w y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [hx, hx, S.part_inner h, S.part_inner h]
  have h₁ : ⟪w ψ, ψ⟫_ℂ = ⟪ψ, S.part h 0 1 t ψ⟫_ℂ := by
    have he := hw 0 ψ
    rw [S.part_first h t] at he
    exact (congrArg (inner ℂ (w ψ)) he).trans (hi _ _)
  have hn : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  have h₂ : ⟪ψ, S.part h 1 1 t ψ⟫_ℂ = ⟪w ψ, S.part h 1 0 t ψ⟫_ℂ := by
    rw [hw 1 ψ, hi]
  refine ⟨w ψ,?_,h₁,?_⟩
  · rw [hx, S.part_norm h, S.part_norm h, hψ]
  · rw [h₂, inner_sub_left, inner_sub_right, inner_sub_right, h₁, hn]
    ring

omit [CompleteSpace H] in
private theorem defect (hψ : ‖ψ‖ = 1) {v : H} (hv : ‖v‖ = 1) :
    ‖v - ψ‖ ^ 2 = 2 * (1 - (⟪v, ψ⟫_ℂ).re) := by
  rw [@norm_sub_sq ℂ, hv, hψ]
  change 1 ^ 2 - 2 * (⟪v, ψ⟫_ℂ).re + 1 ^ 2 = _
  ring

private theorem split_bound (hψ : ‖ψ‖ = 1) (t : ℝ) :
    ‖⟪ψ, S.part h 1 1 t ψ⟫_ℂ - ⟪ψ, S.part h 0 1 t ψ⟫_ℂ - ⟪ψ, S.part h 1 0 t ψ⟫_ℂ + 1‖ ≤
      (1 - (⟪ψ, S.part h 0 1 t ψ⟫_ℂ).re) + (1 - (⟪ψ, S.part h 1 0 t ψ⟫_ℂ).re) := by
  obtain ⟨v,hv,h₁,h₂⟩ := S.split h hψ t
  rw [h₂, show ∀ a b c : ℂ, a + b + c - 1 - b - c + 1 = a by intros; ring]
  have h₃ := defect hψ hv
  have h₄ := defect hψ (v := S.part h 1 0 t ψ) (by rw [S.part_norm h, hψ])
  rw [h₁] at h₃
  rw [← inner_conj_symm, Complex.conj_re] at h₄
  refine (norm_inner_le_norm _ _).trans ?_
  linarith only [h₃,h₄,sq_nonneg (‖v - ψ‖ - ‖S.part h 1 0 t ψ - ψ‖)]

end Slot

/-- The derivative of the modular matrix element of the second vector is
the difference of the relative entropies on the algebra and its commutant. -/
theorem hasDerivAt_last (h : Regular M ψ Ω) (hψ : ‖ψ‖ = 1)
    (hi : IntegrableOn (integrand (score M (expect ψ) (expect Ω))) (Ioi 0))
    (hi' : IntegrableOn (integrand (score M.commutant (expect ψ) (expect Ω))) (Ioi 0)) :
    HasDerivAt (fun t : ℝ => ⟪ψ, motion (standard h.last h.last') t ψ⟫_ℂ)
      (Complex.I * (((relative M (expect ψ) (expect Ω) -
        relative M.commutant (expect ψ) (expect Ω)) / (2 * Real.pi) : ℝ) : ℂ)) 0 := by
  let S := slot H
  have h₁ := hasDerivAt_motion (S.space h) (S.put 1 0 ψ) ((S.integrable_iff h hψ).mp hi)
  have h₂ := hasDerivAt_motion (S.flip.space h.symm) (S.flip.put 1 0 ψ)
    ((S.flip.integrable_iff h.symm hψ).mp hi')
  rw [← S.relative_eq h hψ] at h₁
  rw [← S.flip.relative_eq h.symm hψ] at h₂
  have e₁ : (fun t : ℝ => ⟪S.put 1 0 ψ, motion (S.space h) t (S.put 1 0 ψ)⟫_ℂ) =
      fun t => ⟪ψ, S.part h 1 0 t ψ⟫_ℂ := funext fun t => by
    change ⟪S.put 1 0 ψ, S.flow h t (S.put 1 0 ψ)⟫_ℂ = _
    rw [S.flow_put h, S.put_inner, ite_eq_left ⟨rfl,rfl⟩]
  have e₂ : (fun t : ℝ => ⟪S.flip.put 1 0 ψ, motion (S.flip.space h.symm) t (S.flip.put 1 0 ψ)⟫_ℂ) =
      fun t => ⟪ψ, S.part h 0 1 (-t) ψ⟫_ℂ := funext fun t => by
    change ⟪S.put 0 1 ψ, S.flip.flow h.symm t (S.put 0 1 ψ)⟫_ℂ = _
    rw [S.flip_flow h, S.flow_put h, S.put_inner, ite_eq_left ⟨rfl,rfl⟩]
  rw [e₁] at h₁
  rw [e₂] at h₂
  have h₃ : HasDerivAt (fun t : ℝ => ⟪ψ, S.part h 0 1 t ψ⟫_ℂ)
      (-(Complex.I * ((relative M.commutant (expect ψ) (expect Ω) / (2 * Real.pi) : ℝ) : ℂ))) 0 := by
    have h₂' : HasDerivAt (fun t : ℝ => ⟪ψ, S.part h 0 1 (-t) ψ⟫_ℂ)
        (Complex.I * ((relative M.commutant (expect ψ) (expect Ω) / (2 * Real.pi) : ℝ) : ℂ))
        (-(0:ℝ)) := by
      rwa [neg_zero]
    have hc := h₂'.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
    rw [neg_one_smul] at hc
    refine hc.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [Function.comp_apply, neg_neg]
  have hz (i k : Fin 2) : ⟪ψ, S.part h i k 0 ψ⟫_ℂ = 1 := by
    have hp := S.part_neg h i k 0 ψ
    have h0 : S.part h i k 0 ψ = ψ := by
      have hf := S.flow_put h i k 0 ψ
      rw [show S.flow h 0 = 1 from unitary_zero _] at hf
      have ha := congrArg (adjoint (S.put i k)) hf
      change adjoint (S.put i k) (S.put i k ψ) = _ at ha
      rw [S.take_put, S.take_put, ite_eq_left ⟨rfl,rfl⟩, ite_eq_left ⟨rfl,rfl⟩] at ha
      exact ha.symm
    rw [h0, inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hd := product_deriv h₃ h₁ (by
      rw [Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, neg_zero]) (by
      rw [Complex.I_mul_re, Complex.ofReal_im, neg_zero]) (hz 0 1) (hz 1 0) (S.split_bound h hψ)
  have e₃ : (fun t : ℝ => ⟪ψ, S.part h 1 1 t ψ⟫_ℂ) =
      fun t => ⟪ψ, motion (standard h.last h.last') t ψ⟫_ℂ := funext fun t => by
    rw [S.part_last h]
  rw [e₃] at hd
  refine hd.congr_deriv ?_
  push_cast
  ring

/-- The difference of the relative entropies is the full modular logarithm. -/
theorem balance (h : Regular M ψ Ω) (hψ : ‖ψ‖ = 1)
    (hi : IntegrableOn (integrand (score M (expect ψ) (expect Ω))) (Ioi 0))
    (hi' : IntegrableOn (integrand (score M.commutant (expect ψ) (expect Ω))) (Ioi 0))
    (hk : IntegrableOn (gap (standard h.last h.last') ψ) (Ioi 0)) :
    relative M (expect ψ) (expect Ω) - relative M.commutant (expect ψ) (expect Ω) =
      entropy (standard h.last h.last') ψ := by
  have he := (hasDerivAt_last h hψ hi hi').unique (hasDerivAt_motion _ ψ hk)
  have hr := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero he)
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  exact (div_left_inj₀ hp).mp hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
