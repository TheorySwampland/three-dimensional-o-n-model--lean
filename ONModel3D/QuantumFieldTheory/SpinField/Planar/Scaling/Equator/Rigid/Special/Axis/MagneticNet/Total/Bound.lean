module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Expectation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Property
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate

/-! The adjoint word followed by the original word controls the norms
of translated cutoff pulse products on the vacuum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open scoped InnerProductSpace ContDiff Topology

private theorem ofFn_rev {ι : Type*} {k : ℕ} (f : Fin k → ι) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  exact Fin.ext (by simp only [Fin.val_rev, Nat.sub_sub, Nat.add_comm])

private theorem reverse_prod_eq_star {S : Type*} [Monoid S] [StarMul S] (w : List S)
    (hw : ∀ a ∈ w, IsSelfAdjoint a) : w.reverse.prod = star w.prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := (hw a (by simp)).star_eq
    have htail := ih (fun b hb => hw b (by simp [hb]))
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      star_mul, ha, htail]

private def duplicate {S : Type*} {k : ℕ} (a : Fin k → S) : Fin (k+k) → S :=
  Fin.append (fun i => a i.rev) a

section Clock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ} {A : ℝ} {B : ℕ → Fin k → E →L[ℂ] E}
    {χ : Fin k → ℝ → ℝ} (h : Clock C Ω) (hc : Controlled C B A)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hχc : ∀ i, HasCompactSupport (χ i))
    (hself : ∀ n i, IsSelfAdjoint (B n i))

include hc hself

theorem Clock.real_average_word_norm_bound :
    ∃ R : ℝ, ∀ n (u : Fin k → ℝ), ‖(List.ofFn (fun i =>
      realConjugate C (u i) (average h (hχ i).continuous (hχc i) (B n i)))).prod Ω‖ ≤ R := by
  let B₂ (n : ℕ) := duplicate (B n)
  have hBc : Controlled C B₂ A := by
    refine ⟨hc.1, fun n i s hs h₁ => ?_⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [B₂, duplicate, Fin.append_left] using hc.2 n j.rev s hs h₁
    · simpa only [B₂, duplicate, Fin.append_right] using hc.2 n j s hs h₁
  have hχ₂ : ∀ i, ContDiff ℝ ∞ (duplicate χ i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [duplicate, Fin.append_left] using hχ j.rev
    · simpa only [duplicate, Fin.append_right] using hχ j
  have hχc₂ : ∀ i, HasCompactSupport (duplicate χ i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [duplicate, Fin.append_left] using hχc j.rev
    · simpa only [duplicate, Fin.append_right] using hχc j
  obtain ⟨R,hR⟩ := h.real_average_word_bound hBc hχ₂ hχc₂
  refine ⟨Real.sqrt R, fun n u => ?_⟩
  let F (i : Fin k) := realConjugate C (u i) (average h (hχ i).continuous (hχc i) (B n i))
  have hF : ∀ a ∈ List.ofFn F, IsSelfAdjoint a := by
    intro a ha
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' F a).mp ha
    exact h.real_conjugate_self _ (average_self h _ _ (hself n i))
  have hdup : (fun i => realConjugate C (duplicate u i)
      (average h (hχ₂ i).continuous (hχc₂ i) (B₂ n i))) = duplicate F := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [B₂, duplicate, Fin.append_left, F]
    · simp only [B₂, duplicate, Fin.append_right, F]
  have hn := hR n (duplicate u)
  rw [hdup] at hn
  dsimp only [duplicate] at hn
  rw [List.ofFn_fin_append, ofFn_rev, List.prod_append, reverse_prod_eq_star _ hF,
    ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at hn
  change ‖((‖(List.ofFn F).prod Ω‖ : ℝ) : ℂ) ^ 2‖ ≤ R at hn
  apply Real.le_sqrt_of_sq_le
  simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn

end Clock

namespace Traces

open Critical Filter MeasureTheory NonGaussian Margin
open QFTInfra.WightmanAxiom
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M} (T : Traces hm) {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))

local notation "C" => clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

theorem translated_norm_bound {k : ℕ} (b : Fin k → Letter) (τ : Fin k → ℝ → ℝ)
    (hτ : ∀ i, ContDiff ℝ ∞ (τ i)) (hτc : ∀ i, HasCompactSupport (τ i)) :
    ∃ R : ℝ, ∀ n (u : Fin k → ℝ), ‖(List.ofFn (fun i =>
      C (u i : ℂ) * average H (hτ i).continuous (hτc i) (T.op (b i) (level_pos n)) *
        C (-(u i : ℂ)))).prod (vacuum Q)‖ ≤ R := by
  obtain ⟨A,hA⟩ := T.controlled r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd b
    (fun n _ => (n:ℝ)+1) (fun n _ => level_pos n)
    (fun n _ => le_add_of_nonneg_left (Nat.cast_nonneg n))
  simpa only [realConjugate] using
    Clock.real_average_word_norm_bound H hA hτ hτc (fun n i => T.op_self (b i) (level_pos n))

end Traces

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
