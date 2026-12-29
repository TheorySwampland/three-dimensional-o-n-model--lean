module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Product
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Pairs dominated by the Euclidean products inherit their estimate. The
total weight of the combination multiplies the error once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Probe (Clock increments)
open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {S : ℕ → E →L[ℂ] E} {a : ℕ → ℝ} {b τ : ℝ}

/-- The pair belongs to K times the closed convex hull of the family,
expressed by real functionals. -/
def Dominated (g : Set (E × E)) (K : ℝ) (x : E × E) : Prop :=
  ∀ (l : E × E →L[ℝ] ℝ) (m : ℝ), (∀ v ∈ g, |l v| ≤ m) → |l x| ≤ K * m

/-- Readings of products of slices from the family at depths below 2b,
each paired with the adjoint product at the reflected depths. -/
def products [CompleteSpace E] (C : ℂ → E →L[ℂ] E) (Ω : E) (A : Set (E →L[ℂ] E)) (b : ℝ) :
    Set (E × E) :=
  {v | ∃ (k : ℕ) (B : Fin k → E →L[ℂ] E) (s : Fin k → ℝ), (∀ i, ‖B i‖ ≤ 1 ∧ B i ∈ A) ∧
    (∀ i, 0 < increments s i) ∧ (∀ i, 0 < increments (fun i => 2*b - s i.rev) i) ∧
    v = (ray C Ω B s I,ray C Ω (fun i => star (B i.rev)) (fun i => 2*b - s i.rev) I)}

/-- The smearing polynomial evaluated at the Euclidean point. -/
def lift (S : ℕ → E →L[ℂ] E) (n : ℕ) (b : ℝ) : E →L[ℂ] E :=
  ∑ j ∈ Finset.range (n+1), ((I*b)^j / (j.factorial:ℂ)) • S j

theorem lift_apply (S : ℕ → E →L[ℂ] E) (n : ℕ) (b : ℝ) (x : E) :
    lift S n b x = expand S (n+1) (I*b) x := by
  simp only [lift,expand,sum_apply,smul_apply]

theorem dominated_bound {g : Set (E × E)} {K e : ℝ} {x : E × E} (hx : Dominated g K x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E →L[ℝ] F) (D : E →L[ℂ] E)
    (hg : ∀ v ∈ g, ‖Φ (D v.1 + D v.2)‖ ≤ e) : ‖Φ (D x.1 + D x.2)‖ ≤ K * e := by
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (Φ (D x.1 + D x.2))
  let D' := D.restrictScalars ℝ
  let T : E × E →L[ℝ] ℝ := l.comp (Φ.comp
    (D'.comp (ContinuousLinearMap.fst ℝ E E) + D'.comp (ContinuousLinearMap.snd ℝ E E)))
  have hT (v : E × E) : T v = l (Φ (D v.1 + D v.2)) := rfl
  have hh := hx T e fun v hv => by
    rw [hT]
    exact ((l.le_of_opNorm_le hl _).trans_eq (one_mul _)).trans (hg v hv)
  rw [hT,he] at hh
  exact (le_abs_self _).trans hh

theorem pair_estimate [CompleteSpace E] (h : Clock C Ω) (hS : Smear C S a) (hb : 0 < b)
    (hτ : 0 < τ) {A : Set (E →L[ℂ] E)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (Φ : E →L[ℝ] F) (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖)
    (hz : ∀ (k : ℕ) (B : Fin k → E →L[ℂ] E) (u : Fin k → ℝ) (c : ℂ), (∀ i, B i ∈ A) →
      (∀ i, |u i| ≤ τ) → Φ (S 0 ((c • placed C B u) Ω + star (c • placed C B u) Ω)) = 0)
    {K : ℝ} {x : E × E} (hx : Dominated (products C Ω A b) K x) (n : ℕ) :
    ‖Φ (lift S n b x.1 + lift S n b x.2)‖ ≤ K * error a n b τ := by
  refine dominated_bound hx Φ (lift S n b) ?_
  rintro _ ⟨k,B,s,hB,hs,hs',rfl⟩
  rw [lift_apply,lift_apply]
  refine product_estimate h hS hb hτ (fun i => (hB i).1) hs hs' Φ hΦ (fun y c hy => ?_) n
  refine hz k B _ c (fun i => (hB i).2) fun i => ?_
  -- every depth lies strictly between 0 and 2b
  have pos (r : Fin k → ℝ) (hr : ∀ i, 0 < increments r i) (i : Fin k) : 0 < r i := by
    cases k with
    | zero => exact i.elim0
    | succ k =>
      induction i using Fin.induction with
      | zero => simpa only [Probe.increments_zero] using hr 0
      | succ i ih =>
        have hi := hr i.succ
        rw [Probe.increments_succ] at hi
        linarith only [hi,ih]
  have h₁ := pos s hs i
  have h₂ := pos _ hs' i.rev
  rw [Fin.rev_rev] at h₂
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg y)).trans hy <;>
    linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
