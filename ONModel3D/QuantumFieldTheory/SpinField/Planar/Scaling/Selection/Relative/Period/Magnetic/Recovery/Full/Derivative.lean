module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background

/-! The jet of the private derivative inserts the varying vector in each child once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Report (Step)
open Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {m n : ℕ}
    (S : Step F u Δ σ m A Θ) (K : Reference.Channel (width m) A)
local notation "W" => Mass F u
local notation "E" => (A → W)
local notation "I" => Child m S.r

def pick (a : I → A) : E →L[ℝ] I → W :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (a i)

def linear (U : E) : E →L[ℝ] E :=
  ContinuousLinearMap.pi fun c => ∑ a : I → A, probability K c a •
    ((productMap S).linearDeriv (pick S a U)).comp (pick S a)

set_option maxHeartbeats 900000 in
theorem fderiv_eq (U : E) : fderiv ℝ (update S K) U = linear S K U := by
  unfold linear
  refine HasFDerivAt.fderiv (hasFDerivAt_pi.mpr fun c => ?_)
  exact HasFDerivAt.fun_sum (u := univ) (x := U) (A := fun a : I → A => fun y =>
    probability K c a • productMap S (pick S a y))
    (A' := fun a : I → A => probability K c a •
      ((productMap S).linearDeriv (pick S a U)).comp (pick S a))
    (fun a _ => (((productMap S).hasFDerivAt (pick S a U)).comp U
      (pick S a).hasFDerivAt).const_smul (probability K c a))

theorem derivative_at (U D : E) (c : A) :
    fderiv ℝ (update S K) U D c = ∑ a : I → A, probability K c a •
      ∑ i, productMap S (Function.update (fun l => U (a l)) i (D (a i))) := by
  rw [fderiv_eq,linear,ContinuousLinearMap.pi_apply]
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply]
  rfl

open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Magnetic.Germ (formal specialize formal_sum formal_mul)
open Local (letter multiply)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {U : (ι → ℝ) → A → Mass F u} (hU : AnalyticAt ℝ U 0)

def derivative (U : (ι → ℝ) → E) : Values n E →L[ℝ] Values n E :=
  apply (expand hn ψ (fderiv ℝ (update S K) ∘ U))

def term (U : (ι → ℝ) → E) (D : E) (T : W →L[ℝ] ℝ) (a : I → A) (i : I) (z : ι → ℝ) :=
  T (productMap S (Function.update (fun l => U z (a l)) i (D (a i))))

include hU

omit [DecidableEq ι] in
theorem term_analytic (D : E) (T : W →L[ℝ] ℝ) (a : I → A) (i : I) :
    AnalyticAt ℝ (term S U D T a i) 0 :=
  (T.analyticAt _).comp (replace_analytic i (productMap S) (fun l z => U z (a l))
    (fun l => (ContinuousLinearMap.proj (a l) : E →L[ℝ] W).analyticAt _ |>.comp hU) _)

set_option maxHeartbeats 700000 in
theorem evaluate_derivative (D : Values n E) (c : A) (T : W →L[ℝ] ℝ) :
    evaluate (letter (derivative S K hn ψ U D) c) T =
      ∑ j, (∑ a : I → A, probability K c a •
        ∑ i, specialize ψ (formal (term S U (D j) T a i))) * basis n j := by
  let T' := T.comp (ContinuousLinearMap.proj c : E →L[ℝ] W)
  change evaluate (derivative S K hn ψ U D) T' = _
  rw [derivative,Local.evaluate_right]
  refine sum_congr rfl fun j _ => congrArg (· * basis n j) ?_
  rw [evaluate_expand hn ψ ((analytic S K (U 0)).fderiv.comp hU)]
  let p (a : I → A) (z : ι → ℝ) := ∑ i, term S U (D j) T a i z
  have hp (a) : AnalyticAt ℝ (p a) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => term_analytic S hU _ _ _ _
  change specialize ψ (formal (fun z => T (fderiv ℝ (update S K) (U z) (D j) c))) = _
  simp only [derivative_at,map_sum,map_smul,smul_eq_mul]
  change specialize ψ (formal (fun z => ∑ a, probability K c a * p a z)) = _
  rw [formal_sum (u := fun a z => probability K c a * p a z)
    (fun a => analyticAt_const.mul (hp a)),map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [formal_mul analyticAt_const (hp a),map_mul,constant]
  unfold p
  rw [formal_sum (term_analytic S hU _ _ _),map_sum]

set_option maxHeartbeats 700000 in
theorem derivative_letter (D : Values n E) (c : A) :
    letter (derivative S K hn ψ U D) c =
      ∑ a : I → A, probability K c a • ∑ i,
        multiply n (productMap S)
          (Function.update (fun l => letter (expand hn ψ U) (a l)) i (letter D (a i))) := by
  refine expand_ext fun T => ?_
  rw [evaluate_derivative S K hn ψ hU]
  have he {J : Type} [Fintype J] (g : J → Values n W) :
      evaluate (∑ i, g i) T = ∑ i, evaluate (g i) T := by
    simp only [evaluate,Finset.sum_apply,map_sum,sum_smul]
    rw [sum_comm]
  have hs (b : ℝ) (v : Values n W) : evaluate (b • v) T = b • evaluate v T := by
    simp only [evaluate,Pi.smul_apply,map_smul,smul_eq_mul,smul_sum,smul_smul]
  rw [he]
  simp only [Finset.sum_mul,smul_mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [hs,he,← smul_sum]
  refine congrArg (_ • ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let x (l : I) (z : ι → ℝ) := U z (a l)
  have hx : ∀ l, AnalyticAt ℝ (x l) 0 :=
    fun l => ((ContinuousLinearMap.proj (a l) : E →L[ℝ] W).analyticAt _).comp hU
  have hv : (fun l => letter (expand hn ψ U) (a l)) = fun l => expand hn ψ (x l) :=
    funext fun l => (expand_map hn ψ hU (ContinuousLinearMap.proj (a l) : E →L[ℝ] W)).symm
  rw [hv,varying_jet i T (productMap S) hn ψ x hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
