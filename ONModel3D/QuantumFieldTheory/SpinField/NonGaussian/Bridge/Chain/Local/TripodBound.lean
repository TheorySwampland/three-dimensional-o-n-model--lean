module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Tripod
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Subset

/-! A pointwise bound for two legs which end at one double, for all positions of the legs. The bound is a sum of two products of integrable powers of the distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Qualification (amplitude amplitude_pos amplitude_antitone)
open Long.Profile (Selected)
open NearLeg (width width_pos budget budget_mono)
open Charge.Tail (radius)
open Dipole (corr)
open Critical (mem_box_norm slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ρ C : ℝ}
  {n L : ℕ} {u w : Site}


/-- The inverse distance to the origin in units of the scale. -/
def nearness (n : ℕ) (w : Site) : ℝ := (2:ℝ)^n/max 1 ‖w‖

theorem nearness_pos (n : ℕ) (w : Site) : 0 < nearness n w :=
  div_pos (by positivity) (lt_max_of_lt_left one_pos)

theorem site_one (hw : w ≠ 0) : 1 ≤ ‖w‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  refine le_trans ?_ (norm_le_pi_norm w i)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

/-- The density of a box at a distance within a fixed multiple of the scale. -/
theorem density_bound (hν : IsFreeBoundaryState betaChi ν) (hη : 0 ≤ η) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Selected ν η n → ∀ r : ℕ, 0 < r → r ≤ L*2^n →
      boxDensity ν r ≤ C*axial ν (2^n)*((2:ℝ)^n/r)^2 := by
  obtain ⟨a,ha,hl⟩ := axial_lower hν
  have hs := slidingConstant_pos
  refine ⟨2/a+slidingConstant*(2/a)*L^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn hsel r hr hrL
  have he := hl n hn (hsel.weak hη)
  rw [Nat.mul_comm 3,pow_mul] at he
  have hp : (0:ℝ) < 2^n := by positivity
  have hA := Threshold.axial_pos hν (2^n)
  have small {r : ℕ} (hr : 0 < r) (hle : r ≤ 2^n) : boxDensity ν r ≤ 2/a*axial ν (2^n)*((2:ℝ)^n/r)^2 := by
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
    have hX := boxSum_pos hν (2^n)
    have hh := boxSum_ratio_of_record hν (Budget.IsRecord.of_le hsel (by linarith only [hη]) :
      Budget.IsRecord (Budget.dyadicLog (boxSum ν)) 1 n) zero_le_one hr hle
    rw [Real.rpow_one,Real.rpow_one,div_le_iff₀ hX] at hh
    rw [boxDensity,div_le_iff₀ (by positivity)]
    refine hh.trans ?_
    have h₁ : boxSum ν (2^n) ≤ axial ν (2^n)*((2:ℝ)^n)^3/a := by
      rw [le_div_iff₀ ha]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
      linarith only [he]
    calc _ ≤ 2*(r/(2:ℝ)^n)*(axial ν (2^n)*((2:ℝ)^n)^3/a) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by field_simp
  have hq : 0 ≤ ((2:ℝ)^n/r)^2 := by positivity
  rcases le_or_gt r (2^n) with h | h
  · refine (small hr h).trans ?_
    have : 0 ≤ slidingConstant*(2/a)*(L:ℝ)^2*axial ν (2^n)*((2:ℝ)^n/r)^2 := by positivity
    linarith only [this]
  · have h₁ := Adaptive.density_far hν (by positivity : 0 < 2^n) h.le
    have h₂ := small (by positivity : 0 < 2^n) le_rfl
    rw [Nat.cast_pow,Nat.cast_two,div_self hp.ne',one_pow,mul_one] at h₂
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
    have h₃ : 1 ≤ (L:ℝ)^2*((2:ℝ)^n/r)^2 := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [← mul_div_assoc,one_le_div hr']
      exact_mod_cast hrL
    have h₄ : 0 ≤ slidingConstant*(2/a*axial ν (2^n)) := by positivity
    have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
    have h₆ : 0 ≤ 2/a*axial ν (2^n)*((2:ℝ)^n/r)^2 := by positivity
    linarith only [h₁.trans (mul_le_mul_of_nonneg_left h₂ hs.le),h₅,h₆]

/-- The width of a leg at a distance within a fixed multiple of the scale. -/
theorem width_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hC : 0 < C)
    (h : width ν ρ n ≤ C*amplitude ν (2^n)) (hu : 1 ≤ ‖u‖) (hL : ‖u‖ ≤ L*2^n) (hL' : 1 ≤ L) :
    ∃ i : ℕ, (2:ℝ)^i ≤ ‖u‖ ∧ width ν ρ i ≤ C*(2*L)^ρ*amplitude ν (2^n)*((2:ℝ)^n/‖u‖)^ρ := by
  obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near hu one_lt_two
  refine ⟨i,h₁,?_⟩
  have hp : (0:ℝ) < 2^n := by positivity
  have hq : (0:ℝ) < 2^i := by positivity
  have hu₀ := zero_lt_one.trans_le hu
  have hb := amplitude_pos hν (2^n)
  have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL'
  rw [pow_succ] at h₂
  rcases le_or_gt i n with hi | hi
  · have hm := budget_mono ν ρ hi
    rw [budget,budget] at hm
    have h₃ : width ν ρ i ≤ ((2:ℝ)^n/2^i)^ρ*width ν ρ n := by
      rw [Real.div_rpow hp.le hq.le,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
      exact hm
    have h₄ : ((2:ℝ)^n/2^i)^ρ ≤ (2*L)^ρ*((2:ℝ)^n/‖u‖)^ρ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hρ
      rw [← mul_div_assoc,div_le_div_iff₀ hq hu₀]
      have := mul_le_mul_of_nonneg_left h₂.le hp.le
      have h₅ := mul_le_mul_of_nonneg_right hLR (by positivity : 0 ≤ 2*(2:ℝ)^n*2^i)
      linarith only [this,h₅]
    calc _ ≤ _ := h₃
      _ ≤ (2*L)^ρ*((2:ℝ)^n/‖u‖)^ρ*(C*amplitude ν (2^n)) :=
        mul_le_mul h₄ h (width_pos hν ρ n).le (by positivity)
      _ = _ := by ring
  · have h₃ := (Relative.width_anti hν hρ hi.le).trans h
    have h₄ : 1 ≤ (2*L)^ρ*((2:ℝ)^n/‖u‖)^ρ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.one_le_rpow ?_ hρ
      rw [← mul_div_assoc,one_le_div hu₀]
      have : 0 ≤ (L:ℝ)*2^n := by positivity
      linarith only [hL,this]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ C*amplitude ν (2^n))
    linarith only [h₃,h₅]

theorem vertex_four (hν : IsFreeBoundaryState betaChi ν) (u w x : Site) : vertex ν u w x = fourPoint ν x x u w := by
  rw [← Adaptive.lattice_visit hν,vertex]
  change _ = corr ν _
  rw [← Dipole.corr_inv,inv_div]

variable (W : World ν η U v)
include W

/-- Two legs which end at the double at the origin, for all positions of the legs in a fixed box. -/
theorem vertex_envelope (L : ℕ) (hL : 1 ≤ L) : ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 3 ∧ 0 < C ∧ ∀ᶠ i in U,
    ∀ u ∈ box (L*2^(v i)), ∀ w ∈ box (L*2^(v i)), vertex ν u w 0 ≤ C*(axial ν (2^(v i))*amplitude ν (2^(v i)))*
      (nearness (v i) u^ρ*nearness (v i) w^2+nearness (v i) w^ρ*nearness (v i) u^2) := by
  have hν := W.joint.free
  obtain ⟨F,hF,hW⟩ := W.normal
  obtain ⟨ρ,C₁,h₁,h₂,hC₁,hb⟩ := Long.Profile.bounds hν hF hW W.pos W.small
  have hρ : 0 ≤ ρ := by linarith only [h₁,W.small]
  obtain ⟨Z,hZ,hc⟩ := NearLeg.control hν hρ h₂
  obtain ⟨C₂,hC₂,hd⟩ := density_bound hν W.pos.le L
  obtain ⟨C₃,hC₃,hp⟩ := pair_bound hν W.pos.le
  have hZ₀ := zero_lt_one.trans_le hZ
  have hb₁ := amplitude_pos hν 1
  let K := Z*C₂*(C₁*(2*L)^ρ)
  let K' := 2*(L^2+C₃)*(C₁/amplitude ν 1)
  have hK : 0 < K := by positivity
  have hK' : 0 < K' := by positivity
  refine ⟨ρ,K+K',hρ,h₂,by positivity,?_⟩
  filter_upwards [W.joint.grows.eventually (hb 0),W.joint.grows.eventually hd,W.joint.grows.eventually hp,
    W.joint.selected] with i e₁ e₂ e₃ hs
  set n := v i
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  have hw : width ν ρ n ≤ C₁*amplitude ν (2^n) := by
    simpa only [Nat.sub_zero,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] using (e₁ hs 0 le_rfl).charged
  have hpn : (0:ℝ) < 2^n := by positivity
  have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL
  -- the shorter leg carries the width
  have main {u w : Site} (hu : u ∈ box (L*2^n)) (hw' : w ∈ box (L*2^n)) (h : ‖u‖ ≤ ‖w‖) :
      vertex ν u w 0 ≤ (K+K')*(axial ν (2^n)*amplitude ν (2^n))*(nearness n u^ρ*nearness n w^2) := by
    have nu := nearness_pos n u
    have nw := nearness_pos n w
    have bu : ‖u‖ ≤ L*2^n := by have := mem_box_norm.mp hu; push_cast at this; exact this
    have bw : ‖w‖ ≤ L*2^n := by have := mem_box_norm.mp hw'; push_cast at this; exact this
    have hU : 0 ≤ axial ν (2^n)*amplitude ν (2^n) := by positivity
    have hN : 0 ≤ nearness n u^ρ*nearness n w^2 := by positivity
    rw [vertex_four hν]
    by_cases h₀ : u = 0
    · subst h₀
      have hh : fourPoint ν 0 0 0 w ≤ 2*twoPoint ν w := by
        have ht : 0 ≤ Bridge.deficit ν 0 0 0 w := by
          rw [StatisticalMechanics.free_unique hν free_at_chi]; exact deficit_nonneg betaChi_pos.le _ _ _ _
        rw [Bridge.deficit,sub_zero,sub_zero,← twoPoint_eq] at ht
        have h1 : twoPoint ν 0 ≤ 1 := (le_abs_self _).trans (StatisticalMechanics.PhaseDiagram.abs_spinTwoPoint_le_one ν _)
        have := mul_le_mul_of_nonneg_right h1 (twoPoint_nonneg hν w)
        linarith only [ht,this]
      have h₃ := e₃ hs w
      rw [div_le_iff₀ hA] at h₃
      have h₄ : (1:ℝ) ≤ L^2*nearness n w^2 := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rw [nearness,← mul_div_assoc,one_le_div (lt_max_of_lt_left one_pos)]
        refine max_le ?_ bw
        have : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
        nlinarith only [this,hLR]
      have h₅ : 1 ≤ C₁/amplitude ν 1*(amplitude ν (2^n)*nearness n 0^ρ) := by
        have hm := budget_mono ν ρ (Nat.zero_le n)
        rw [budget,budget,pow_zero,Real.one_rpow,one_mul] at hm
        have ha : amplitude ν 1 ≤ width ν ρ 0 := by
          have := Long.Range.self_le_dyadicWeight (amplitude ν) ρ 0
          rwa [pow_zero] at this
        have hn : nearness n (0:Site) = 2^n := by rw [nearness,norm_zero,max_eq_left zero_le_one,div_one]
        rw [hn,div_mul_eq_mul_div,one_le_div hb₁]
        have := ha.trans (hm.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
        linarith only [this]
      have h₆ : 1+C₃*((2:ℝ)^n/max 1 ‖w‖)^2 ≤ (L^2+C₃)*nearness n w^2 := by
        rw [add_mul]; exact add_le_add h₄ le_rfl
      calc fourPoint ν 0 0 0 w ≤ 2*((L^2+C₃)*nearness n w^2*axial ν (2^n))*1 := by
            rw [mul_one]
            exact hh.trans (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right h₆ hA.le)) zero_le_two)
        _ ≤ 2*((L^2+C₃)*nearness n w^2*axial ν (2^n))*(C₁/amplitude ν 1*(amplitude ν (2^n)*nearness n 0^ρ)) :=
          mul_le_mul_of_nonneg_left h₅ (by positivity)
        _ = K'*(axial ν (2^n)*amplitude ν (2^n))*(nearness n 0^ρ*nearness n w^2) := by simp only [K']; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK]) hU) hN
    · have u₁ := site_one h₀
      have w₁ := u₁.trans h
      obtain ⟨j,j₁,j₂⟩ := width_bound (n := n) hν hρ hC₁ hw u₁ bu hL
      have h₃ := hc j u w j₁ (j₁.trans h)
      have hr : 0 < radius w := Nat.cast_pos (α := ℝ) |>.mp (by rw [NearLeg.cast_radius]; exact zero_lt_one.trans_le w₁)
      have h₄ := e₂ hs (radius w) hr (by
        have : (radius w:ℝ) ≤ L*2^n := by rw [NearLeg.cast_radius]; exact bw
        exact_mod_cast this)
      rw [NearLeg.cast_radius] at h₄
      have en : nearness n u = 2^n/‖u‖ := by rw [nearness,max_eq_right u₁]
      have em : nearness n w = 2^n/‖w‖ := by rw [nearness,max_eq_right w₁]
      rw [← en] at j₂
      rw [← em] at h₄
      calc fourPoint ν 0 0 u w ≤ Z*(C₂*axial ν (2^n)*nearness n w^2)*(C₁*(2*L)^ρ*amplitude ν (2^n)*nearness n u^ρ) :=
            h₃.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₄ hZ₀.le) j₂ (width_pos hν ρ j).le (by positivity))
        _ = K*(axial ν (2^n)*amplitude ν (2^n))*(nearness n u^ρ*nearness n w^2) := by simp only [K]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK']) hU) hN
  intro u hu w hw'
  have nu := nearness_pos n u
  have nw := nearness_pos n w
  rcases le_total ‖u‖ ‖w‖ with h | h
  · refine (main hu hw' h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  · rw [vertex_comm]
    refine (main hw' hu h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
