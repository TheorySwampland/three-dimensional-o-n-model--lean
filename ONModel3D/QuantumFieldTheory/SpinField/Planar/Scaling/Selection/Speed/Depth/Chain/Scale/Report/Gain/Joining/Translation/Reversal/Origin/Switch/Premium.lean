module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve a fixed small factor per required site by lowering the spatial exponent and enlarging the scalar bound of the packet envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset
open Precision.Partition (Objects)
open Turn
open Turn.Draw (Marked)
open scoped Classical

variable {m M j N : ℕ} {H q q' K K' ρ B x y : ℝ}
    {X V : Finset Site} {P : Objects}
    {u v : ℕ → Finset Site → ℝ}

open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

structure Discount (ρ : ℝ) (u v : ℕ → Finset Site → ℝ) : Prop where
  pos : 0 < ρ
  le : ρ ≤ 1
  prior : ∀ j X, 0 < u j X
  later : ∀ j X, 0 < v j X
  piece : ∀ j X, u j X ≤ ρ^X.card * v j X

theorem envelope_discount (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (hq : 0 < q) (hq' : 0 < q')
    (hK : 0 < K) (hK' : 0 < K') (ha : q'^2 ≤ ρ*q^2) (hb : K ≤ ρ*K') :
    Discount ρ (envelope m M q K) (envelope m M q' K') := by
  refine ⟨hρ,h₁,fun _ => envelope_pos hq hK,fun _ => envelope_pos hq' hK',?_⟩
  intro i X
  have hc := width_pos m
  let c := (((width m:ℝ)^M)⁻¹)^i
  have ht : 0 ≤ c := by unfold c; positivity
  let n := X.card-1
  have hs : ρ^(n+1) ≤ ρ^X.card :=
    pow_le_pow_of_le_one hρ.le h₁ (by unfold n; omega)
  change K*c/(q^2)^n ≤ ρ^X.card * (K'*c/(q'^2)^n)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ρ*K'*c*(ρ*q^2)^n := mul_le_mul (mul_le_mul_of_nonneg_right hb ht)
      (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)
    _ = ρ^(n+1) * (K'*c) * (q^2)^n := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)

theorem Discount.packet (d : Discount ρ u v) (j : ℕ)
    (hX : X ⊆ Acceleration.Register.support P) :
    (∏ Y ∈ P, u j Y) ≤ ρ^X.card * ∏ Y ∈ P, v j Y := by
  have hc : X.card ≤ ∑ Y ∈ P, Y.card :=
    (card_le_card hX).trans (card_biUnion_le (s := P) (t := id))
  calc
    _ ≤ ∏ Y ∈ P, (ρ^Y.card * v j Y) :=
      prod_le_prod₀ (fun Y _ => (d.prior j Y).le) (fun Y _ => d.piece j Y)
    _ = ρ^(∑ Y ∈ P, Y.card) * ∏ Y ∈ P, v j Y := by
      rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one d.pos.le d.le hc)
      (prod_nonneg (fun Y _ => (d.later j Y).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
