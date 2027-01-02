module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Panel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed moment of the whole record price controls all products of retained legs. The upper bound on the cost per leg is independent of the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged

open Finset Filter Real WordJet PowerSeries
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Panel A) (g : T.Test → X → Direction) (q : T.Test → ℝ) (x : X)
    {Z B M H D E η ε : ℝ} {k r j d : ℕ}

def Covered (k r : ℕ) (B E : ℝ) :=
  ∃ H : T.Ω → ℝ, (∀ o ∈ T.atoms, Bounded T g x k B (H o) o) ∧
    ∑ o ∈ T.atoms, q (T.joint o) * ((H o)^k)^r ≤ E^r

theorem pay (k r d : ℕ) (hk : k*r ≤ 4*d) (hr : 1 ≤ r) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : WordJet.Table, t.moment k 1 (4*d) ≤ exp (TreeJet.Leaf.charge ε*j) →
    ∑ o ∈ t.atoms, t.q o * ((8*t.size k 1 o)^k)^r ≤ exp (ε*j)^r := by
  filter_upwards [TreeJet.Leaf.absorb (half_pos he) ((8:ℝ)^(k*r))] with j hj t ht
  have hq := (TreeJet.Leaf.smaller t hk).trans ht
  simp only [← pow_mul,mul_pow,mul_left_comm (t.q _) ((8:ℝ)^(k*r)),← mul_sum]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ 8^(k*r))).trans ?_
  refine (mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_natCast_mul,exp_le_exp,← add_mul,← mul_assoc]
  have hh : TreeJet.Leaf.charge ε ≤ ε/16 := min_le_right ..
  have hl := le_mul_of_one_le_left he.le (Nat.one_le_cast.mpr hr)
  exact mul_le_mul_of_nonneg_right (by linarith only [hh,he,hl]) (Nat.cast_nonneg _)

set_option maxHeartbeats 1300000 in
theorem cover (k r : ℕ) (hr : 1 ≤ r) (he : 0 < ε) :
    ∃ d ≥ k, ∀ D ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ (T : Panel A) (g : T.Test → X → Direction) (q : T.Test → ℝ) (x : X)
        (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hp : T.Positive q),
        T.legs.card ≤ j → base ∘ g = q →
        (∀ o ∈ T.atoms, ∀ i ∈ T.legs, |T.score q o i| ≤ B) →
        let U := T.ordinary g q hg hq hp
        (∀ i ∈ U.legs.insertNone, ∑ o ∈ U.atoms, U.q o *
          Profile.gauge U d x o i ^ (Profile.degree d*(4*d)) ≤
          D * exp (TreeJet.Leaf.charge ε/3*j)) →
        Covered T g q x k r (B+1) (exp (ε*j)) := by
  let d := k+k*r
  have hd : k ≤ d := Nat.le_add_right ..
  have hk : k*r ≤ 4*d := by unfold d; omega
  refine ⟨d,hd,fun D hD => ?_⟩
  filter_upwards [pay k r d hk hr he,TreeJet.Leaf.panel_moment (A := A) (X := X) k d he hD hd]
    with j h₁ h₂ T g q x hg hq hp hl hz hb U hu
  let t := U.table x
  refine ⟨fun o => 8*t.size k 1 o,bounded T g q x hg hq hp hz hb k,?_⟩
  have hy := h₁ t (h₂ T g x q hg hq hp hl hu)
  change ∑ o ∈ T.atoms, (base ∘ g) (T.joint o) * ((8*t.size k 1 o)^k)^r ≤ _ at hy
  rw [hz] at hy
  exact hy

omit [NormedSpace ℝ X] in
theorem Covered.moment {f : T.Ω → Direction} (h : Covered T g q x k r B E)
    (hp : T.Positive q) (hM : 0 ≤ M)
    (hf : ∀ o ∈ T.atoms, ∀ H, Bounded T g x k B H o → testNorm k H⁻¹ (f o) ≤ M) :
    ∑ o ∈ T.atoms, q (T.joint o)*testNorm k 1 (f o)^r ≤ (E*M)^r := by
  obtain ⟨H,hb,hq⟩ := h
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (pow_nonneg hM _))
  rw [sum_mul]
  refine sum_le_sum fun o ho => ?_
  have hi := hb o ho
  have hn := zero_lt_one.trans_le hi.one
  have hh := WordJet.Refine.recover_radius (inv_pos.mpr hn)
    (inv_le_one_of_one_le₀ hi.one) k (f o)
  rw [inv_inv] at hh
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ..) (hh.trans
    (mul_le_mul_of_nonneg_left (hf o ho _ hi) (pow_nonneg hn.le _))) _) (hp.joint o ho).le

omit [NormedSpace ℝ X] in
theorem Bounded.product {o : T.Ω} (h : Bounded T g x k B H o)
    (S : Finset T.I) (hS : S ⊆ T.legs) :
    testNorm k H⁻¹ (∏ i ∈ S, T.leg g o i x) ≤ B^S.card := by
  simpa only [prod_const] using WordJet.prod_le (test_one k H⁻¹).le S
    (fun i => T.leg g o i x) (B := fun _ => B) (fun i hi => h.leg i (hS hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged
end
