module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Combine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the norm of a terminal prediction by using the actual
finite conditional average as the terminal test. Centering is done
on the fine support and commutes with the whole chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open Reference Reading Reading.Orbit UniqueCFT.Report Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω]

def center (p : Law Ω) (a : Ω → ℝ) (x : Ω) := a x - p.mean a

theorem center_zero (p : Law Ω) (a : Ω → ℝ) : p.mean (center p a) = 0 := by
  unfold center
  rw [p.mean_sub,p.mean_const,sub_self]

theorem center_le (p : Law Ω) (a : Ω → ℝ) : size p (center p a) ≤ size p a := by
  apply Real.sqrt_le_sqrt
  have he (x : Ω) : center p a x ^ 2 = a x ^ 2 - a x * (2*p.mean a) + p.mean a ^ 2 := by
    rw [center]
    ring
  simp_rw [he]
  rw [p.mean_add,p.mean_sub,p.mean_mul_const,p.mean_const]
  linarith only [sq_nonneg (p.mean a)]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} (hk : K.push q = q)
    {S V : Finset Site} {n : ℕ} {κ ε : ℝ}

theorem expand_size (S : Finset Site) (a : (↥S → A) → ℝ) :
    size (marginal hk S) a = ‖(Hilbert.tests q).expand S a‖ := by
  rw [size]
  have he := (source hk).norm_expand S a
  exact (congrArg Real.sqrt he.symm).trans (Real.sqrt_sq (norm_nonneg _))

theorem expand_law (S : Finset Site) (a : (↥S → A) → ℝ) :
    (source hk).law ((Hilbert.tests q).expand S a) = (marginal hk S).mean a := by
  rw [← (source hk).total_average S]
  simp_rw [(source hk).average_expand (show S ⊆ S from le_rfl)]
  rfl

include hk in
theorem expand_const (S : Finset Site) (c : ℝ) :
    (Hilbert.tests q).expand S (fun _ => c) = c • (Hilbert.tests q).one := by
  have ho := localize_one hk S
  rw [Sample.localize_apply,Sample.projection] at ho
  simp_rw [Sample.average_one] at ho
  conv_rhs => rw [← ho]
  simp only [Tests.expand,smul_sum,one_smul]

theorem expand_center (S : Finset Site) (a : (↥S → A) → ℝ) (t : ℕ) :
    (step hk ^ t) ((Hilbert.tests q).expand S (center (marginal hk S) a)) =
      centered hk t ((Hilbert.tests q).expand S a) := by
  have he (j : ℕ) : (step hk ^ j) (Hilbert.tests q).one = (Hilbert.tests q).one := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ,mul_apply_eq_comp,constant,ih]
  change (step hk ^ t) ((Hilbert.tests q).expand S
    (a - fun _ => (marginal hk S).mean a)) = _
  rw [← Tests.expand_sub,expand_const hk,map_sub,map_smul,he,centered,expand_law]

theorem local_size (S : Finset Site) (f : Hilbert q) :
    size (marginal hk S) (fun y => (source hk).average S y f) =
      ‖(source hk).localize S f‖ := by
  rw [expand_size,Sample.localize_apply,Sample.projection]

theorem box_bound (h : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ < 1)
    (hs : inputs K S n ⊆ V) (J : Finset (↥V)) (a : (↥V → A) → ℝ)
    (hε : 0 ≤ ε) (he : ∀ G, Reads Jᶜ G →
      |(marginal hk V).mean (fun x => a x * G x)| ≤
        ε * size (marginal hk V) a * size (marginal hk V) G) :
    ‖(source hk).localize S ((step hk ^ (n+1)) ((Hilbert.tests q).expand V a))‖ ≤
      (Real.exp (J.card * ((1-κ)^n * κ⁻¹)) - 1 + ε) * size (marginal hk V) a := by
  let f := (step hk ^ (n+1)) ((Hilbert.tests q).expand V a)
  let g := fun y => (source hk).average S y f
  rw [← local_size]
  have he' := exterior hk h hf hκ hu hs J a hε he g
  have hd : size (marginal hk S) g ^ 2 ≤
      (Real.exp (J.card * ((1-κ)^n * κ⁻¹)) - 1 + ε) *
        size (marginal hk V) a * size (marginal hk S) g := by
    rw [size_sq]
    refine (le_abs_self _).trans ?_
    simp_rw [sq]
    exact he'
  rcases (size_nonneg (marginal hk S) g).eq_or_lt with hz | hz
  · have hu' := sub_pos.mpr hu
    refine hz.ge.trans (mul_nonneg (add_nonneg ?_ hε) (size_nonneg _ _))
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  rw [sq] at hd
  exact le_of_mul_le_mul_right hd hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
