module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! For fine nets the value of a level does not depend on the zoom, up to an
error which vanishes uniformly. A large zoom is a chain of ratios below two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Read (Apart)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {U q γ η c C : ℝ}

/-- The values at two zooms agree in the limit of fine nets. -/
def Near (S : LatticeFamily) (K : Set (FieldLaw 2)) (r r' : ℝ) : Prop :=
  ∀ (hr : 0 < r) (hr' : 0 < r') (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∀ (N : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ j in atTop, d.Differ S K ρ N r r' hr hr' j j ε

theorem size_eventually {r ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ j in atTop, 204 * (r⁻¹ * fraction j) * d.trim j ≤ ρ := by
  have h := (fraction_bound.tendsto_width_ratio d.A).const_mul (204*r⁻¹)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hρ] with j hj
  refine le_trans (le_of_eq ?_) hj
  change _ = 204*r⁻¹ * (fraction j * d.trim j)
  ring

theorem Near.symm {r r' : ℝ} (h : d.Near S K r r') : d.Near S K r' r := by
  intro hr' hr ρ hρ hρ' N ε hε
  filter_upwards [h hr hr' ρ hρ hρ' N ε hε] with j hj Q hQ n hn l y hy i t V V' hV hV'
  rw [abs_sub_comm]
  exact hj Q hQ n hn l y hy i t V' V hV' hV

theorem Near.refl (hK : K ⊆ family S) (r : ℝ) : d.Near S K r r := by
  intro hr hr' ρ _ _ N ε hε
  refine .of_forall fun j Q hQ n _ l y _ i t V V' hV hV' => ?_
  rw [hV'.unique d hV (hK hQ),sub_self,abs_zero]
  exact hε.le

theorem Near.trans (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) {r s t : ℝ} (hs : 0 < s) (h : d.Near S K r s) (h' : d.Near S K s t) :
    d.Near S K r t := by
  intro hr ht ρ hρ hρ' N ε hε
  filter_upwards [h hr hs ρ hρ hρ' N (ε/2) (half_pos hε),h' hs ht ρ hρ hρ' N (ε/2) (half_pos hε),
    d.size_eventually (r := s) hρ] with j hj hj' hsize Q hQ n hn l y hy i k V V' hV hV'
  obtain ⟨W,hW⟩ := d.level_exists hS hg hη hc hC hs hρ hρ' hsize Q l hy i k
  have h₁ := hj Q hQ n hn l y hy i k V W hV hW
  have h₂ := hj' Q hQ n hn l y hy i k W V' hW hV'
  have := abs_sub_le V' W V
  linarith

theorem near_all (h : d.Changes S K U q γ) (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) {r : ℝ} (hr : 0 < r) :
    d.Near S K r 1 := by
  have hstep {x s : ℝ} (hx : 0 < x) (hs : 1 ≤ s) (hs' : s < 2) : d.Near S K (x*s) x := by
    intro hxs hx' ρ hρ _ N ε hε
    obtain ⟨e,_,hes,he⟩ := d.differ_ratio h hU hq hγ hS hg hη hc hC hK hKi hxs hx'
      (le_mul_of_one_le_right hx.le hs) (by nlinarith) hρ N
    filter_upwards [he,hes.tendsto_atTop_zero.eventually_le_const hε] with j hj hj'
    intro Q hQ n hn l y hy i t V V' hV hV'
    exact (hj Q hQ n hn l y hy i t V V' hV hV').trans hj'
  have hchain {x s : ℝ} (hx : 0 < x) (hs : 1 ≤ s) (hs' : s < 2) (p : ℕ) :
      d.Near S K (x*s^p) x := by
    induction p with
    | zero => rw [pow_zero,mul_one]; exact Near.refl d hK x
    | succ p ih =>
      have hp : 0 < x*s^p := mul_pos hx (pow_pos (by linarith) p)
      rw [pow_succ,← mul_assoc]
      exact Near.trans d hS hg hη hc hC hp (hstep hp hs hs') ih
  have hroot {v : ℝ} (hv : 1 ≤ v) : ∃ (s : ℝ) (p : ℕ), 1 ≤ s ∧ s < 2 ∧ s^p = v := by
    obtain ⟨p,hp⟩ := exists_nat_gt v
    have hp₀ : 0 < (p:ℝ) := by linarith
    have hp₁ : p ≠ 0 := by rintro rfl; simp at hp₀
    refine ⟨v^((p:ℝ)⁻¹),p,Real.one_le_rpow hv (inv_nonneg.mpr hp₀.le),?_,
      Real.rpow_inv_natCast_pow (by linarith) hp₁⟩
    have h₂ : v < (2:ℝ)^p := hp.trans (by exact_mod_cast Nat.lt_two_pow_self)
    calc
      _ < ((2:ℝ)^p)^((p:ℝ)⁻¹) := Real.rpow_lt_rpow (by linarith) h₂ (inv_pos.mpr hp₀)
      _ = 2 := Real.pow_rpow_inv_natCast (by norm_num) hp₁
  rcases le_total 1 r with h₁ | h₁
  · obtain ⟨s,p,hs,hs',he⟩ := hroot h₁
    have := hchain one_pos hs hs' p
    rwa [he,one_mul] at this
  · obtain ⟨s,p,hs,hs',he⟩ := hroot ((one_le_inv₀ hr).mpr h₁)
    have := hchain hr hs hs' p
    rw [he,mul_inv_cancel₀ hr.ne'] at this
    exact Near.symm d this

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
