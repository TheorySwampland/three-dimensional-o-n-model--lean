module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Entrance
import Mathlib.Tactic

/-! A single-box price for all test functions on a periodic graph.
Only sparsity on the lifted box is needed. The selected representatives
remain fixed across all values of the logarithmic threshold. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

variable {β : ℝ}

theorem price (hβ : 0 < β) (H : ℕ) (hH : 0 < H) :
    ∃ C > (0:ℝ), ∀ {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
      (p : Site →+ T) (h : ℝ), 0 < h → h ≤ 1 → ∀ x : T → ℝ, 0 ≤ x → x ≤ 1 →
      let m := Sign.m (Sign.interaction β p) (fun _ => h) x
      let M := Sign.M (Sign.interaction β p) (fun _ => h) x
      let X := fun i u => M (i+p u) (i+p u)
      let P := fun i => i + p (rep H (X i))
      ∀ i s, 0 ≤ s → Sparse H (X i) (Real.exp (-s)) → ∀ w,
        Cost.price h p m P w i ≤ C * Real.exp (4*s) * Route.energy h p m M w (5*H) i := by
  obtain ⟨B,hB,he⟩ := entrance hβ H hH
  let F := B^2 * Route.charge β (box (5*H)).card
  have hF : 0 ≤ F := mul_nonneg (sq_nonneg _) (Route.charge_pos ..).le
  have hG := surface_nonneg H
  have hC := factor_pos hB.le hF hG
  refine ⟨_,hC,?_⟩
  intro T _ _ _ p h hh hu x hx hx' m M X P i s hs hb w
  let D := Route.energy h p m M w (5*H) i
  have ht := Sign.interaction_symm β p
  have hn := Sign.interaction_nonneg hβ.le p
  have hm : ∀ j, 0 ≤ m j := Sign.m_nonneg ht hn (fun _ => hh.le) x
  have hM : ∀ j k, 0 ≤ M j k := Sign.M_nonneg ht hn (fun _ => hh.le) x
  have hD : 0 ≤ D := Route.energy_nonneg hh hm hM p w (5*H) i
  have hm' : m i ≤ 1 := (le_abs_self _).trans ((Sign.abs_m_le
    (c := fun _ => h) ht x i).trans (by rw [abs_of_nonneg (hx i)]; exact hx' i))
  have hi : h*m i*(w i)^2 ≤ Real.exp (2*s) * D :=
    (Route.mass_le hh hm hM w (center_mem p i (5*H))).trans
      (le_mul_of_one_le_left hD (Real.one_le_exp (by positivity)))
  have hrep : Sparse H (values p M i) (Real.exp (-s)) := hb
  have h₁ := mass hβ hh hx hx' hH hrep w hs
  have h₂ := jump hβ hh hx hx' hH hrep w
  refine (compare p m (position H p M) w i hB.le hF hG
    (mul_nonneg (Real.exp_pos _).le hD) (hm i) hm' hi h₁ h₂
    (he p h hh hu x hx hx' i s hb w)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hs])) hC.le) hD

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
