module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Accept
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divide by the auxiliary dipole mass after summing all sampled
endpoints. Only one inverse block density remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Relative.Weak (State)
open Component (value value_nonneg)

def factor (C c : ℝ) (k : ℕ) := ((k:ℝ)+1) * (k+2).factorial * (C+1)^k / c^(k+1)

private theorem divide {C c u N v a b : ℝ} {k : ℕ} (hc : 0 < c) (hu : 0 < u) (hN : 0 < N)
    (h : v * (c*u*N)^(k+1) ≤ ((k:ℝ)+1) * (k+2).factorial * ((C+1)*u*N)^k * (a+N*b)) :
    v ≤ factor C c k / u * (a/N + b) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (c*u*N)^(k+1))
  refine h.trans_eq ?_
  rw [factor,mul_pow (c*u),mul_pow c,mul_pow ((C+1)*u),mul_pow (C+1),pow_succ u,pow_succ N]
  field_simp

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {R : Rotor V E} {D : Finset Site} {P : Site → V} {C c u f M : ℝ}

theorem Row.transfer (h : Row R P D C u f M) (hc : 0 < c)
    {X : List Site} {Y n : List V} (hX : ∀ x ∈ X, x ∈ D)
    (hx : X.length = Y.length + 1) (hn : n.length ≤ 1)
    (hb : Pad.Bound (State.ofGraph R.base 1 P) D X (c*u)) :
    ∃ z X', (X.map P).Perm (z :: X') ∧
      value R (X.map P) Y [] n ≤ factor C c Y.length / u *
        (f * (∑ y : ↥D, value R (X.map P) Y [] (P y :: n)) / D.card +
          Mark.price R P D u f z * value R X' Y [z] n) := by
  have hH : 0 ≤ (C+1)*u*D.card :=
    mul_nonneg (mul_nonneg (add_nonneg (zero_le_one.trans h.cost) zero_le_one)
      h.density.le) (Nat.cast_nonneg _)
  have hm (x : V) (ha : x ∈ X.map P) : R.moment x 1 ≤ f := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact h.magnet ⟨y,hX _ hy⟩
  have hp (x : V) (ha : x ∈ X.map P) :
      sample R D P 1 (evaluation x) ≤ (C+1)*u*D.card := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact h.ordinary ⟨y,hX _ hy⟩
  have hk : (X.map P).length = Y.length+1 := by rw [List.length_map,hx]
  obtain ⟨z,X',hz,ht⟩ := accept R hH h.field h.price_nonneg hk hn hk hm hp
    (fun z _ => h.price_one z) (fun z _ => h.price_two z)
  have hw := sample_lower R hb
  rw [hx] at hw
  exact ⟨z,X',hz,divide hc h.density h.size_pos
    ((mul_le_mul_of_nonneg_left hw (value_nonneg ..)).trans ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
end
