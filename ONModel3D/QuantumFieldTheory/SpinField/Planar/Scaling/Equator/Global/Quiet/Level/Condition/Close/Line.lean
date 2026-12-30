module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare two nonnegative fields via their pointwise minimum.
Every step is bounded by a common reference field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Equator.Prior.Volume (Weight haar)
open Turn (tilted ensemble)
open Sphere.Probe.Box (pair)

variable {Λ S D : Finset Site} {f g u : ↥Λ → ℝ} {N : ℕ} {K t : ℝ}

theorem line (hN : 0 < N) (ht : 0 < t) (hs : Disjoint S D)
    (hf : 0 ≤ f) (hg : f ≤ g) (hu : g ≤ (N:ℝ) • u) (hk : pair 0 u u ≤ K)
    (he : ∀ i : ↥Λ, i.val ∉ D → f i = g i)
    (hi : ∀ a, f ≤ a → a ≤ g → Equator.Prior.cmi (ensemble (tilted a)) ∅ S D ≤ t^2) :
    variation (tilted g) (tilted f) S ≤ N * (t * price K) := by
  let b : ↥Λ → ℝ := fun i => (g i - f i) / N
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hb : 0 ≤ b := fun i => div_nonneg (sub_nonneg.mpr (hg i)) hN'.le
  have hd : ∀ i : ↥Λ, i.val ∉ D → b i = 0 := by
    intro i hx
    rw [show b i = (g i - f i) / N from rfl,he i hx,sub_self,zero_div]
  have ha : f + N • b = g := by
    funext i
    rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,show b i = (g i - f i) / N from rfl,mul_div_cancel₀ _ hN'.ne']
    ring
  have hh : b ≤ u := fun i => (div_le_iff₀' hN').mpr
    ((sub_le_self (g i) (hf i)).trans (hu i))
  have h := path hs hd hf hb ((pair_le hb hh).trans hk) ht (N := N) (by rw [ha]; exact hi)
  rwa [ha] at h

theorem variation_symm (w v : Weight) (S : Finset Site) :
    variation w v S = variation v w S :=
  MeasureTheory.integral_congr_ae (.of_forall fun _ => abs_sub_comm _ _)

theorem two_lines (hN : 0 < N) (ht : 0 < t) (hs : Disjoint S D)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hu : f ≤ (N:ℝ) • u) (hv : g ≤ (N:ℝ) • u) (hk : pair 0 u u ≤ K)
    (he : ∀ i : ↥Λ, i.val ∉ D → f i = g i)
    (hi : ∀ a, 0 ≤ a → (∀ i : ↥Λ, i.val ∉ D → a i = f i) →
      Equator.Prior.cmi (ensemble (tilted a)) ∅ S D ≤ t^2) :
    variation (tilted f) (tilted g) S ≤ 2 * N * (t * price K) := by
  have hm : 0 ≤ f ⊓ g := le_inf hf hg
  have h₁ (i : ↥Λ) (h : i.val ∉ D) : (f ⊓ g) i = f i := by
    rw [Pi.inf_apply,he i h,inf_idem]
  have h₂ (i : ↥Λ) (h : i.val ∉ D) : (f ⊓ g) i = g i := (h₁ i h).trans (he i h)
  have h := line hN ht hs hm inf_le_left hu hk h₁ fun a hl hr =>
    hi a (hm.trans hl) fun i hx => le_antisymm (hr i) ((h₁ i hx).ge.trans (hl i))
  have h' := line hN ht hs hm inf_le_right hv hk h₂ fun a hl hr =>
    hi a (hm.trans hl) fun i hx => le_antisymm ((hr i).trans (he i hx).ge)
      ((h₁ i hx).ge.trans (hl i))
  rw [variation_symm] at h'
  refine (variation_triangle _ _ _ _).trans ((add_le_add h h').trans_eq ?_)
  rw [← two_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
