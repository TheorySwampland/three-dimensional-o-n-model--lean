module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the temporal bound over the sites near a test and the spatial
bound over all others. The number of near sites is polynomial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset Real
open Critical (mem_box_norm)
open Recovery.Layer.Band
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open StatisticalMechanics.ExternalField (length)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

theorem sum_exp_norm {c : ℝ} (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ S : Finset Site, ∑ v ∈ S, exp (-(c*‖v‖)) ≤ C := by
  have hs := StatisticalMechanics.ExternalField.Limit.summable_exp_length
    (show 0 < c/3 by positivity)
  refine ⟨(∑' v : Site, exp (-(c/3*length v)))+1,by positivity,fun S => ?_⟩
  refine (sum_le_sum fun v _ => Real.exp_le_exp.mpr (neg_le_neg ?_)).trans
    ((hs.sum_le_tsum S fun _ _ => (Real.exp_pos _).le).trans (le_add_of_nonneg_right zero_le_one))
  have hl : length v ≤ 3*‖v‖ := by
    refine (sum_le_sum fun i _ => ?_).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rfl)
    exact (Int.norm_eq_abs (v i)).symm.trans_le (norm_le_pi_norm v i)
  linarith only [mul_le_mul_of_nonneg_left hl hc.le]

private theorem near_count (r N i l : ℕ) :
    let R := width r*(8*N+i+41)+2*r+2*l+2
    ((box R).card:ℝ) ≤
      (82*(width r:ℝ)+4*r+5)^3*(1+(N:ℝ))^3*(1+(l:ℝ))^3*(1+(i:ℝ))^3 := by
  intro R
  have hw : (0:ℝ) ≤ width r := Nat.cast_nonneg _
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  let P := (1+(N:ℝ))*(1+(l:ℝ))*(1+(i:ℝ))
  have h₁ : 8*(N:ℝ)+i+41 ≤ 41*P := by
    have h : (1+(N:ℝ))*(1+(i:ℝ)) ≤ P := by
      unfold P
      nlinarith only [mul_nonneg (mul_nonneg (add_nonneg zero_le_one hN)
        (add_nonneg zero_le_one hi)) hl]
    nlinarith only [h,mul_nonneg hN hi,hN,hi]
  have h₂ : 4*(r:ℝ)+4*l+5 ≤ (4*r+5)*P := by
    have h : 1+(l:ℝ) ≤ P := by
      unfold P
      nlinarith only [mul_nonneg hN (add_nonneg zero_le_one hl),mul_nonneg
        (mul_nonneg (add_nonneg zero_le_one hN) (add_nonneg zero_le_one hl)) hi]
    nlinarith only [h,mul_nonneg hr hl,mul_le_mul_of_nonneg_left h
      (show 0 ≤ 4*(r:ℝ)+5 by positivity),hl]
  have h₃ : 2*(R:ℝ)+1 ≤ (82*(width r:ℝ)+4*r+5)*P := by
    unfold R
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₁ hw,h₂]
  rw [box_card]
  push_cast
  exact (pow_le_pow_left₀ (by positivity) h₃ 3).trans_eq (by unfold P; ring)

theorem count {c : ℝ} (hc : 0 < c) (r : ℕ) :
    ∃ C > (0:ℝ), ∀ (N i l : ℕ) (S : Finset Site) (b : Site → ℝ),
      (∀ v ∈ S, b v ≤ (1+(N:ℝ))*exp (-(c*i))) →
      (∀ v ∈ S, ∀ n : ℕ, 8*N ≤ n → i ≤ n → 40 ≤ n → ((Tree.combine n r+l:ℕ):ℝ) < ‖v‖ →
        b v ≤ exp (-(c*n))) →
      ∑ v ∈ S, b v ≤ C*(1+(N:ℝ))^4*(1+(l:ℝ))^3*exp (-(c/2*i)) := by
  classical
  have hw : (0:ℝ) < width r := by exact_mod_cast width_pos r
  let c' := c/(4*width r)
  obtain ⟨Z,hZ,hsum⟩ := sum_exp_norm (show 0 < c' by positivity)
  let A := (82*(width r:ℝ)+4*r+5)^3
  let D := ((3:ℕ).factorial:ℝ)/(c/2)^3*exp (c/2)
  refine ⟨A*D+exp c*Z,by positivity,?_⟩
  intro N i l S b hnear hfar
  let R := width r*(8*N+i+41)+2*r+2*l+2
  let e := exp (-(c/2*i))
  have hx : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hy : 1 ≤ 1+(l:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [← sum_filter_add_sum_filter_not S (fun v => v ∈ box R)]
  have h₁ : ∑ v ∈ S with v ∈ box R, b v ≤ A*D*(1+(N:ℝ))^4*(1+(l:ℝ))^3*e := by
    have hcard : ((S.filter fun v => v ∈ box R).card:ℝ) ≤ (box R).card :=
      Nat.cast_le.mpr (card_le_card fun v hv => (mem_filter.mp hv).2)
    have hp : (1+(i:ℝ))^3*exp (-(c*i)) ≤ D*e := by
      have := polynomial_exp 3 (b := c/2) (by positivity) (Nat.cast_nonneg (α := ℝ) i)
      rwa [show 2*(c/2)*(i:ℝ) = c*i by ring] at this
    calc
      _ ≤ ∑ v ∈ S with v ∈ box R, (1+(N:ℝ))*exp (-(c*i)) :=
        sum_le_sum fun v hv => hnear v (mem_filter.mp hv).1
      _ = ((S.filter fun v => v ∈ box R).card:ℝ)*((1+(N:ℝ))*exp (-(c*i))) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ (A*(1+(N:ℝ))^3*(1+(l:ℝ))^3*(1+(i:ℝ))^3)*((1+(N:ℝ))*exp (-(c*i))) :=
        mul_le_mul_of_nonneg_right (hcard.trans (near_count r N i l)) (by positivity)
      _ = A*(1+(N:ℝ))^4*(1+(l:ℝ))^3*((1+(i:ℝ))^3*exp (-(c*i))) := by ring
      _ ≤ A*(1+(N:ℝ))^4*(1+(l:ℝ))^3*(D*e) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have h₂ : ∑ v ∈ S with v ∉ box R, b v ≤ exp c*Z*e := by
    have hpoint (v : Site) (hv : v ∈ S.filter fun v => v ∉ box R) :
        b v ≤ exp c*e*exp (-(c'*‖v‖)) := by
      obtain ⟨hvS,hvR⟩ := mem_filter.mp hv
      have hR : (R:ℝ) < ‖v‖ := lt_of_not_ge fun h => hvR (mem_box_norm.mpr h)
      let V := ⌊‖v‖⌋₊
      have hV : R ≤ V := Nat.le_floor hR.le
      have hV₁ : (V:ℝ) ≤ ‖v‖ := Nat.floor_le (norm_nonneg _)
      have hV₂ : ‖v‖ < V+1 := Nat.lt_floor_add_one _
      let U := V-l-r-1
      let n := U/width r
      have hU : width r*(8*N+i+41) ≤ U := by unfold U R at *; omega
      have hn : 8*N+i+41 ≤ n := (Nat.le_div_iff_mul_le (width_pos r)).mpr
        ((Nat.mul_comm _ _).trans_le hU)
      have hnU : n*width r ≤ U := Nat.div_mul_le_self _ _
      have hn' : U < width r*(n+1) := Nat.lt_mul_div_succ _ (width_pos r)
      have hcomb : Tree.combine n r+l < V := by unfold Tree.combine U R at *; omega
      have hb := hfar v hvS n (by omega) (by omega) (by omega)
        ((Nat.cast_lt.mpr hcomb).trans_le hV₁)
      have hlow : ‖v‖ ≤ 2*(width r:ℝ)*(n+2) := by
        have hh : V+1 ≤ 2*(width r*(n+1))+1 := by unfold U R at *; omega
        have hh' : (V:ℝ)+1 ≤ 2*(width r*(n+1))+1 := by exact_mod_cast hh
        have hw₁ : (1:ℝ) ≤ width r := by exact_mod_cast width_pos r
        linarith only [hh',hV₂,hw₁]
      have hrate : c'*‖v‖ ≤ c/2*(n+2) := by
        refine (mul_le_mul_of_nonneg_left hlow (show 0 ≤ c' by positivity)).trans_eq ?_
        unfold c'
        field_simp
        ring
      have hin : (i:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
      refine hb.trans ?_
      rw [← Real.exp_add,← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith only [hrate,mul_le_mul_of_nonneg_left hin hc.le]
    refine (sum_le_sum hpoint).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsum _) (by positivity)).trans_eq (by ring)
  have h₃ : exp c*Z*e ≤ exp c*Z*(1+(N:ℝ))^4*(1+(l:ℝ))^3*e := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (one_le_pow₀ hy))
  exact (add_le_add h₁ (h₂.trans h₃)).trans_eq (by unfold e; ring)

/-- The same count with a common price for every site. -/
theorem count_price {c : ℝ} (hc : 0 < c) (r : ℕ) :
    ∃ C > (0:ℝ), ∀ (N i l : ℕ) (S : Finset Site) (b : Site → ℝ) (E : ℝ), 0 ≤ E →
      (∀ v ∈ S, b v ≤ (1+(N:ℝ))*exp (-(c*i))*E) →
      (∀ v ∈ S, ∀ n : ℕ, 8*N ≤ n → i ≤ n → 40 ≤ n → ((Tree.combine n r+l:ℕ):ℝ) < ‖v‖ →
        b v ≤ exp (-(c*n))*E) →
      ∑ v ∈ S, b v ≤ C*(1+(N:ℝ))^4*(1+(l:ℝ))^3*exp (-(c/2*i))*E := by
  obtain ⟨C,hC,h⟩ := count hc r
  refine ⟨C,hC,?_⟩
  intro N i l S b E hE hnear hfar
  rcases hE.eq_or_lt with rfl | hE'
  · rw [mul_zero]
    exact sum_nonpos fun v hv => (hnear v hv).trans_eq (mul_zero _)
  have hh := h N i l S (fun v => b v/E) (fun v hv => (div_le_iff₀ hE').mpr (hnear v hv))
    (fun v hv n h₁ h₂ h₃ h₄ => (div_le_iff₀ hE').mpr (hfar v hv n h₁ h₂ h₃ h₄))
  rwa [← sum_div,div_le_iff₀ hE'] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
