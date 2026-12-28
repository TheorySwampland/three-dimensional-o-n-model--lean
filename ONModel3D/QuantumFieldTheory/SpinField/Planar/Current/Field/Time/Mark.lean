module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! High moments of the two physical field laws. An odd ordered cut
leaves one excess positive center. Exchange its terminal field label
against the auxiliary row and sum the received ordinary legs. One
common summable price works for every configuration up to order m. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average Trail
open NonGaussian.Relative.Weak (State)
open Component (between value value_nonneg)

theorem exchange (C c : ℝ) (hC : 1 ≤ C) (hc : 0 < c) (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (R : Rotor V E) (P : Site → V) (D : Finset Site) {u f M : ℝ},
      D.Nonempty → 0 < u → 0 ≤ f → 0 ≤ M → 4*C*f^2 ≤ u →
      (∀ z : ↥D, R.moment (P z) 1 ≤ f) →
      (∀ z : ↥D, D.card * u ≤ C * ∑ y : ↥D, (State.ofGraph R.base 1 P).pair z y) →
      (∀ z : ↥D, (∑ y : ↥D, (State.ofGraph R.base 1 P).pair z y) ≤ C * D.card * u) →
      (∀ y : ↥D, (∑ z : ↥D, fromSite R (P y) (time (P z))) ≤ f * M) →
      (∀ x y : ↥D, (∑ z : ↥D, between (erase R) (P x) [P z] (P y)
        (partition (erase R)) full / (erase R).Z 1) ≤
          C * M * ((State.ofGraph R.base 1 P).pair x y + C * u)) →
      ∃ g : V → ℝ, 0 ≤ g ∧ (∑ z : ↥D, g (P z)) ≤ K * f * M ∧
        ∀ (X : List Site) (Y n : List V), (∀ x ∈ X, x ∈ D) →
        X.length ≤ m → X.length = Y.length + 1 → n.length ≤ 1 →
        Pad.Bound (State.ofGraph R.base 1 P) D X (c*u) →
        ∃ z X', (X.map P).Perm (z :: X') ∧
          value R (X.map P) Y [] n ≤ K / u *
            (f * (∑ y : ↥D, value R (X.map P) Y [] (P y :: n)) / D.card +
             g z * value R X' Y [z] n) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.range (m+1)) (factor C c)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let K := max (4*C^2+10) (factor C c k)
  have he : 4*C^2+10 ≤ K := le_max_left ..
  refine ⟨K,(by linarith only [sq_nonneg C] : (1:ℝ) ≤ 4*C^2+10).trans he,?_⟩
  intro V E _ _ _ R P D u f M hd hu hf hM hs hm hl hp ht hv
  have h : Row R P D C u f M := ⟨hd,hC,hu,hf,hM,hs,hm,hl,hp,ht,hv⟩
  refine ⟨price R P D u f,h.price_nonneg,h.price_sum.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hf) hM),?_⟩
  intro X Y n hX hlen hx hn hb
  obtain ⟨z,X',hz,ht'⟩ := h.transfer hc hX hx hn hb
  have hw : factor C c Y.length ≤ K :=
    (hk Y.length (Finset.mem_range.mpr (by omega))).trans (le_max_right ..)
  refine ⟨z,X',hz,ht'.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw hu.le)
    (add_nonneg (div_nonneg (mul_nonneg hf (Finset.sum_nonneg fun _ _ => value_nonneg ..))
      (Nat.cast_nonneg _)) (mul_nonneg (h.price_nonneg z) (value_nonneg ..))))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
