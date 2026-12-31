module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Energy
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Adj
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Anchor
import Mathlib.Tactic

/-! On a route of vertices with uniformly positive diagonal entries,
the two-leg inequality gives an edge bound without amplitude weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h : ℝ} {x : T → ℝ} {J : ℕ}

theorem field_le (hβ : 0 < β) (p : Site →+ T) (hh : 0 < h)
    (hx : ∀ i, |x i| ≤ 1) (i : T) :
    M (interaction β p) (fun _ => h) x i i ≤ m (interaction β p) (fun _ => h) x i := by
  have hs := interaction_symm β p
  have he := interaction_nonneg hβ.le p
  have h₀ := m_nonneg hs he (fun _ => hh.le) x i
  have h₁ := (le_abs_self _).trans ((abs_m_le (c := fun _ => h) hs x i).trans (hx i))
  exact (M_le_product hs he (fun _ => hh.le) x i i).trans (mul_le_of_le_one_right h₀ h₁)

theorem strong (hβ : 0 < β) (p : Site →+ T) (hh : 0 < h)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (i : T) {U : Finset Site} {a b : Site} {s : ℝ}
    (hu : U ⊆ box J)
    (q : Sign.Route (fun u v => Geometry.Adj u v ∧
      Real.exp (-s) ≤ M (interaction β p) (fun _ => h) x (i+p u) (i+p u) ∧
      Real.exp (-s) ≤ M (interaction β p) (fun _ => h) x (i+p v) (i+p v)) a b U)
    (w : T → ℝ) :
    (w (i+p a) - w (i+p b))^2 ≤ 2 * ((box J).card:ℝ)^2 * Real.exp (2*s) *
      energy h p (m (interaction β p) (fun _ => h) x)
        (M (interaction β p) (fun _ => h) x) w J i := by
  let m₀ := m (interaction β p) (fun _ => h) x
  let K := M (interaction β p) (fun _ => h) x
  let D := energy h p m₀ K w J i
  have hs := interaction_symm β p
  have he := interaction_nonneg hβ.le p
  have hm : ∀ j, 0 ≤ m₀ j := m_nonneg hs he (fun _ => hh.le) x
  have hK : ∀ j k, 0 ≤ K j k := M_nonneg hs he (fun _ => hh.le) x
  have hD : 0 ≤ D := energy_nonneg hh hm hK p w J i
  have hF : 0 ≤ 2 * Real.exp (2*s) * D := by positivity
  have ht (j) : |x j| ≤ 1 := by rw [abs_of_nonneg (hx j)]; exact hx' j
  have hc : |w (i+p a) - w (i+p b)| ≤ U.card * Real.sqrt (2 * Real.exp (2*s) * D) := by
    refine q.change hu (fun u => w (i+p u)) ?_
    intro u hU v huv _ _
    obtain ⟨ha,h₁,h₂⟩ := huv
    have hk : Real.exp (-(2*s)) / 2 ≤ K (i+p u) (i+p v) := by
      rw [show -(2*s) = -s + -s by ring, Real.exp_add]
      refine le_trans ?_ (M_anchor hs he (fun _ => hh.le) (x := x) _ _ (ht _))
      exact div_le_div_of_nonneg_right (mul_le_mul h₁
        (h₂.trans (field_le hβ p hh ht _)) (Real.exp_pos _).le (hK _ _)) zero_le_two
    have hb : (w (i+p u) - w (i+p v))^2 * K (i+p u) (i+p v) ≤ D :=
      edge_le hβ hh hm hK w (Finset.mem_image_of_mem _ hU) (hβ.trans_le (ha.map hβ p i))
    have hd := (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans hb
    rw [Real.exp_neg, ← mul_div_assoc, ← div_eq_mul_inv] at hd
    rw [Real.le_sqrt (abs_nonneg _) hF, sq_abs]
    exact ((div_le_iff₀ (Real.exp_pos _)).mp
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hd)).trans_eq (by ring)
  have hb := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hF] at hb
  have hj : (U.card:ℝ) ≤ (box J).card := Nat.cast_le.mpr (Finset.card_le_card hu)
  refine hb.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2) hF).trans_eq ?_)
  change _ = _ * D
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
