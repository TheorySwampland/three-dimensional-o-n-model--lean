module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Bayes

/-! Average the local change estimate before removing the hidden
input. No independence of the mixed fine law is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Finset
open scoped Classical

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (π : Law Z) (P : Z → Law X) (K : X → Law Y) (f g : X → ℝ)
    (J : Finset I) (e : I → Equiv.Perm X) (R : I → I → Prop) {c D : ℝ}

theorem hidden (he : ∀ i, Function.Involutive (e i)) (hc : 0 ≤ c)
    (h : ∀ z y, ∀ i ∈ J, ∀ x, c * weights (P z) K y x ≤ weights (P z) K y (e i x))
    (hs : ∀ i j, R i j → R j i)
    (ho : ∀ z y, ∀ i ∈ J, ∀ j ∈ J, ¬ R i j → ∀ x,
      score (weights (P z) K y) (e j) f (e i x) = score (weights (P z) K y) (e j) f x)
    (hd : 0 < D) (hD : ∀ i ∈ J, ((J.filter (R i)).card:ℝ) ≤ D) :
    c / (1+c) * energy (π.bind P).mass J e g - energy (π.bind P).mass J e (f-g) ≤
      2 * D * Coefficient.feedback (π.bind P) K g g := by
  rw [← marginal _ K g,← marginal _ K (f-g),mul_sum,← sum_sub_distrib,posterior,mul_sum]
  refine sum_le_sum fun y _ => ?_
  let u := ((π.bind P).posterior K y).mean g
  have hb := π.mean_mono fun z =>
    centered (weights (P z) K y) f g J e R (positive _ _ _) he hc (h z y)
      hs (ho z y) hd hD u
  rw [Law.mean_sub,Law.mean_const_mul,mixture,mixture,Law.mean_const_mul,
    average K π P y (fun x => (g x-u)^2)] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
