module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Exposure

/-!
# Innermost shell induction

The two replicas carry total excess one. In a mixed assignment one
of them has nonpositive excess. A strict deficit is suppressed by the
shell estimate, while a neutral packet can be removed before applying
the induction hypothesis to a strictly shorter packet.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price pack
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Gauge} {δ u ε L H C M T η t E : ℝ}
    {S : Stack} {d n k : ℕ} {P N : List Site} {F : Legs → Legs → ℝ}

private def Good (n d : ℕ) (P N : List Site) (δ u t E : ℝ) (F : Legs → Legs → ℝ) (k : ℕ) : Prop :=
  ∀ A B : List Site, Close n δ u A B → A.length = B.length + 1 →
    A.length + P.length ≤ d → B.length + N.length ≤ d → B.length ≤ k →
      |F (pack A) (pack B)| ≤ cost k * E * t ^ B.length

private theorem remove_sheet (hr : Removal n d P N δ u t E F)
    (ht : 0 < t) (he : 0 ≤ E) (ih : Good n d P N δ u t E F k)
    {A B X Y : List Site} (ha : Close n δ u A B) (hx : Close n δ u X Y)
    (hp : A.length + X.length + P.length ≤ d) (hn : B.length + Y.length + N.length ≤ d)
    (hc : A.length + X.length = B.length + Y.length + 1)
    (hk : B.length + Y.length = k+1)
    (hm : 0 < X.length + Y.length) (hs : X.length ≤ Y.length) :
    |F (back A ++ pack X) (back B ++ pack Y)| ≤
      (1 + cost k * weight (k+1)) * E * t ^ (k+1) := by
  have hy : 0 < Y.length := by omega
  have hw := weight_nonneg (k+1)
  have hc' := cost_pos k
  refine (hr A B X Y ha hx hp hn hy hs).trans ?_
  have hb :
      (if X.length = Y.length then |F (pack A) (pack B)| * weight Y.length else 0) ≤
      cost k * E * t ^ B.length * weight (k+1) := by
    split
    · exact mul_le_mul (ih A B ha (by omega) (by omega) (by omega) (by omega))
        (weight_le (by omega)) (weight_nonneg _) (by positivity)
    · positivity
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) (pow_pos ht Y.length).le).trans_eq ?_
  rw [← hk, pow_add]
  ring

private theorem mixed_le (hr : Removal n d P N δ u t E F)
    (ht : 0 < t) (he : 0 ≤ E) (ih : Good n d P N δ u t E F k)
    (hperm : ∀ U V, F U V =
      F (back (tags false U) ++ pack (tags true U)) (back (tags false V) ++ pack (tags true V)))
    (hswap : ∀ A B X Y, F (back A ++ pack X) (back B ++ pack Y) =
      F (back X ++ pack A) (back Y ++ pack B))
    {A B : List Site} (ha : Close n δ u A B)
    (hp : A.length + P.length ≤ d) (hn : B.length + N.length ≤ d)
    (hc : A.length = B.length + 1) (hk : B.length = k+1)
    (U V : Legs) (hu : U.map Prod.snd = A) (hv : V.map Prod.snd = B)
    (hm : Mixed U V) : |F U V| ≤ (1 + cost k * weight (k+1)) * E * t ^ (k+1) := by
  subst A B
  simp only [List.length_map] at hp hn hc hk
  have h₁ := Terminal.tags_length_add U
  have h₂ := Terminal.tags_length_add V
  have hh (a : Bool) := ha.sub (tags_subset U a) (tags_subset V a)
  rw [hperm]
  by_cases hh' : (tags true U).length ≤ (tags true V).length
  · exact remove_sheet hr ht he ih (hh false) (hh true)
      (by omega) (by omega) (by omega) (by omega) hm.1 hh'
  rw [hswap]
  exact remove_sheet hr ht he ih (hh true) (hh false)
    (by omega) (by omega) (by omega) (by omega) hm.2 (by omega)

private theorem good (hν : IsFreeBoundaryState betaChi ν) (hL : 0 < L)
    (ht : 0 < t) (he : 0 ≤ E)
    (hr : Removal n d P N δ u t E (foldedAt S ν z n Γ L P N))
    (hs : ∀ i, Inside n δ i → |singleAt S ν z n Γ L P N i| ≤ E) (k : ℕ) :
    Good n d P N δ u t E (foldedAt S ν z n Γ L P N) k := by
  induction k with
  | zero =>
    intro A B ha hc hp hn hk
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp hc
    simpa only [cost,List.length_nil,pow_zero,one_mul,mul_one] using! hs p (ha.plus p (by simp))
  | succ k ih =>
    intro A B ha hc hp hn hk
    rcases hk.eq_or_lt with hk | hk
    · have hw := weight_nonneg (k+1)
      have hw' := cost_pos k
      have hb := mixed_le hr ht he ih
        (fun U V => folded_perm_at S ν z n Γ L P N (split_perm U) (split_perm V))
        (transfer S ν z n Γ L P N) ha hp hn hc hk
      refine (pure_le S hν z n Γ hL P N A B hc (by omega) (by positivity) hb).trans ?_
      rw [hk,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_step k) he)
        (pow_pos ht _).le
    exact (ih A B ha hc hp hn (by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (cost_mono (Nat.le_succ k)) he) (pow_pos ht _).le)

theorem terminal (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hL : H ≤ L)
    (hu : 0 < u) (hδ : δ ≤ ε) :
    ∀ᶠ n in Γ.net, ∀ {P N A B}, Target n H L d P N → Close n δ u A B →
      A.length = B.length + 1 → A.length + P.length ≤ d → B.length + N.length ≤ d →
      ∀ R : ℝ, 0 ≤ R → (∀ i, Inside n δ i → |singleAt S ν z n Γ L P N i| ≤ R) →
      |foldedAt S ν z n Γ L P N (pack A) (pack B) / Γ.rate u ^ B.length / cost B.length| ≤
        R + price d T * (Γ.rate ε / Γ.rate u) := by
  filter_upwards [removal h d hL hu hδ] with n hh P N A B ht ha hc hp hn R hR hs
  have ht' := Γ.pos hu
  let D := price d T * (Γ.rate ε / Γ.rate u)
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans (price_one d h.nonneg))
    (div_pos (Γ.pos h.centered.pos) ht').le
  have hr : Removal n d P N δ u (Γ.rate u) (R + D) (foldedAt S ν z n Γ L P N) := by
    intro a b x y h₁ h₂ h₃ h₄ h₅ h₆
    refine (hh ht a b x y h₁ h₂ h₃ h₄ h₅ h₆).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR) (pow_pos ht' _).le)
      le_rfl) (pow_pos ht' _).le
  have hb := good h.control.free (h.pos.trans_le hL) ht' (add_nonneg hR hD) hr
    (fun i hi => (hs i hi).trans (le_add_of_nonneg_right hD)) B.length A B ha hc hp hn le_rfl
  rw [abs_div,abs_div,abs_of_pos (cost_pos _),abs_of_pos (pow_pos ht' _),
    div_le_iff₀ (cost_pos _),div_le_iff₀ (pow_pos ht' _)]
  exact hb.trans_eq (by unfold D; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
