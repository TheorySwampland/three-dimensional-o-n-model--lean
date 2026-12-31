module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Common
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Result
import Mathlib.Tactic

/-! Bring the first leg back to the start of the drawn second leg.
A lower bound relative to its field then bounds that field from below,
because the diagonal is at most the square of the field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density

open Finset Typical
open Cylinder.Sign (interaction conduct axis)
open Resistance.Spread (route path path_card)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {p : Site →+ T} {β h : ℝ} {σ : T → Spin N}

private theorem square {m D E A q t z : ℝ}
    (hm : 0 < m) (hD : D ≤ m*m)
    (hE : Real.exp (-t)*m ≤ E)
    (hr : Real.exp (-A)*q*E ≤ D)
    (hq : Real.exp (-(z/8)) ≤ q)
    (ha : A + t ≤ z/4) (hz : 0 ≤ z) :
    Real.exp (-z) ≤ D := by
  have hl : Real.exp (-(z/2))*m ≤ D := by
    have he : Real.exp (-(z/2)) ≤ Real.exp (-A) * Real.exp (-(z/8)) * Real.exp (-t) := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [ha,hz]
    refine (mul_le_mul_of_nonneg_right he hm.le).trans ?_
    rw [mul_assoc _ _ m]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le) hE
      (mul_pos (Real.exp_pos _) hm).le
      (mul_nonneg (Real.exp_pos _).le ((Real.exp_pos _).le.trans hq))).trans hr
  have hm' := le_of_mul_le_mul_right (hl.trans hD) hm
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le).trans hl)
  rw [← Real.exp_add]
  exact (congrArg Real.exp (by ring : -z = -(z/2) + -(z/2))).le

theorem return_leg (hβ : 0 < β) (hh : 0 < h) (hu : h ≤ 1)
    {s J : ℕ} (hJ : 0 < J) {t W z : ℝ} (hz : 0 ≤ z)
    (ha : Sign.toll β (Route.budget β) J * (3*(s:ℝ)+1) + (W+t)/J + t ≤ z/4)
    (i : T) (b : Fin 3) (x : Site) {v : Site} (hv : v ∈ cube s)
    (hm : Real.exp (-W) ≤ Sign.field β p h σ (i+p x))
    (he : Real.exp (-t) ≤ conduct β p h σ (i+p x+p v) (i+p x) / Sign.field β p h σ (i+p x))
    (hw : Real.exp (-(z/8)) ≤ Sign.weight |axis σ| ((path b x v).image (fun u => i+p u))) :
    Real.exp (-z) ≤ conduct β p h σ (i+p x) (i+p x) := by
  let S := (path b x v).image (fun u => i+p u)
  let E (a b : T) := β ≤ interaction β p a b
  have d := Route.data hβ p hh hu
  obtain ⟨U,hU,hq⟩ := route b x hv
  obtain ⟨V,hV,hv'⟩ := hq.map (E' := E) (fun u => i+p u)
    (fun _ _ h => h.map hβ p i)
  rw [map_add,← add_assoc] at hv'
  have hj := (Real.exp_pos _).trans_le hm
  have he' := (le_div_iff₀ hj).mp he
  have ht : Real.exp (-(W+t)) ≤ conduct β p h σ (i+p x+p v) (i+p x) := by
    rw [neg_add_rev,Real.exp_add]
    exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans he'
  have hs : V ⊆ S := hV.trans (image_subset_image hU)
  unfold conduct at ht
  rw [← Sign.M_abs] at ht
  have dr := Route.drag d hβ (E := E) (fun _ _ h => h) hJ
    (abs_nonneg _) (axis_bound σ) hv' (Sign.Route.here (i+p x)) hs (empty_subset S) ht
  rw [show Sign.weight |axis σ| ∅ = 1 by simp [Sign.weight],mul_one,Sign.M_abs] at dr
  refine square hj (Sign.M_le_product d.symm d.edge d.source (axis σ) (i+p x) (i+p x))
    he' dr (hw.trans (Sign.weight_anti (abs_nonneg _) (axis_bound σ) hs)) ?_ hz
  have hcard : (S.card:ℝ) ≤ 3*s := by
    exact_mod_cast card_image_le.trans (path_card b x hv)
  exact le_trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_left hcard _)
      (Sign.toll_pos hβ d.pos hJ).le) _) _) ha

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density
