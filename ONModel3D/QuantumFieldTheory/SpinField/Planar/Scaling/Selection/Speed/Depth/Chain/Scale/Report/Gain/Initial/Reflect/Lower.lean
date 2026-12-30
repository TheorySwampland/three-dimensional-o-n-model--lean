module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Extreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A lower bound for the difference of two masses of a
same-sign pair. Charge remote sites only where the pair occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {K m n r R : ℕ} {b : Bands K} {j : Fin (K^2+1)} {T : Word A m → ℝ}
    {θ δ η t u : ℝ} {O N : Set (Word A R)} {z w : Site}

theorem extreme_cost (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hz : StatisticalMechanics.move z (box m) ⊆ box R)
    (hu : u ≤ 1) {s : Bool} {Γ : Set (Word A R)}
    (h : ∀ x ∈ Γ, θ < orient s (logAt p q m x z)) :
    u/3 * both p q (box R) Γ ≤ |chance p (box R) Γ - chance q (box R) Γ| + 2*exp (-θ) := by
  have h₁ := chance_nonneg p Γ
  have h₂ := chance_nonneg q Γ
  have h₃ := mul_le_mul_of_nonneg_right hu (add_nonneg h₁ h₂)
  unfold both
  cases s
  · have ha : chance p (box R) Γ ≤ exp (-θ) := by
      refine small_side hP hq hp hz fun x hx => ?_
      rw [logAt, ← inv_div, Real.log_inv]
      exact h x hx
    linarith only [ha, h₁, h₂, h₃, neg_le_abs (chance p (box R) Γ - chance q (box R) Γ)]
  have ha := small_side hQ hp hq hz (θ := θ) (Γ := Γ) h
  linarith only [ha, h₁, h₂, h₃, le_abs_self (chance p (box R) Γ - chance q (box R) Γ)]

theorem Screen.lower (h : Screen p q T θ δ t r n O N)
    (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hδ : 0 ≤ δ) (hm : StatisticalMechanics.move z (box m) ⊆ box R)
    (hz : StatisticalMechanics.move z (box (b.core j)) ⊆ box n)
    (hw : StatisticalMechanics.move w (box (b.core j)) ⊆ box n)
    (hd : Disjoint (StatisticalMechanics.move z (box (b.core j)))
      (StatisticalMechanics.move w (box (b.core j))))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : u + t ≤ 2*η - (box n).card*δ) (e : Bool × Bool) :
    let Γ : Set (Word A R) := Reflect.twin p q T θ δ η b z w j e
    u/3 * both p q (box R) Γ ≤ |chance p (box R) Γ - chance q (box R) Γ| +
      2 * (exp (-θ) + both p q (box R) (Γ ∩ O) + both p q (box R) N +
        ∑ i ∈ away (box n) b j z w, both p q (box R) (Γ ∩ fault p q T θ δ i)) := by
  rcases e with ⟨kind, s⟩
  intro Γ
  let I := away (box n) b j z w
  let B (i : Site) := Γ ∩ fault p q T θ δ i
  have h₀ := both_nonneg p q (Γ ∩ O)
  have h₁ := both_nonneg p q N
  have h₂ : 0 ≤ ∑ i ∈ I, both p q (box R) (B i) := sum_nonneg fun _ _ => both_nonneg _ _ _
  cases kind
  · let U := (Γ ∩ O) ∪ N ∪ ⋃ i ∈ I, B i
    have hc (x : Word A R) (hx : x ∈ Γ) (hx' : x ∉ U) :
        u/3 * (entries p (box R) x + entries q (box R) x) ≤
          orient s (entries p (box R) x - entries q (box R) x) := by
      refine h.twin hδ hz hw hd hu hu' hs hx
        (fun he => hx' (.inl (.inl ⟨hx,he⟩))) (fun he => hx' (.inl (.inr he))) ?_
        (hp _ x) (hq _ x)
      intro he
      obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp he
      exact hx' (.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hx, he⟩))
    have hcost := (both_union p q (Γ ∩ O ∪ N) (⋃ i ∈ I, B i)).trans
      (add_le_add (both_union p q (Γ ∩ O) N) (both_family p q I B))
    refine (signed_cost hu' hc).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hcost.trans ?_) zero_le_two))
    exact add_le_add (add_le_add (le_add_of_nonneg_left (Real.exp_pos _).le) le_rfl) le_rfl
  have he : ∀ x ∈ Γ, θ < orient s (logAt p q m x z) := fun _ hx => hx.1
  refine (extreme_cost hP hQ hp hq hm hu' he).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right h₀ |>.trans (le_add_of_nonneg_right h₁) |>.trans
      (le_add_of_nonneg_right h₂)) zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
