module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Jet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Flat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Shield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second-order expansion of the pole sensor in the curvature. Below
curvature one the cap has a fixed scale, so the expansion is the product
of those of the source strength and of the flat cap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Sphere
open Sphere.Barrier.Taylor (Expansion)
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem product {C a b p q q₀ q₁ q₂ s : ℝ} (hC : 1 ≤ C) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ C) (hb : |b| ≤ C) (h₀ : |q₀| ≤ C) (h₁ : |q₁| ≤ C) (h₂ : |q₂| ≤ C)
    (hp : |p - (1+a*s+b*s^2)| ≤ C*s^3) (hq : |q - (q₀+q₁*s+q₂*s^2)| ≤ C*s^3) :
    |p*q - (q₀+(q₁+a*q₀)*s+(q₂+a*q₁+b*q₀)*s^2)| ≤ 10*C^2*s^3 := by
  have hC' := zero_le_one.trans hC
  have h3 : 0 ≤ s^3 := pow_nonneg hs.1 3
  have h31 : s^3 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have h21 : s^2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have h2 : 0 ≤ s^2 := sq_nonneg s
  have small {u v : ℝ} (hu : |u| ≤ C) (hv : 0 ≤ v) (hv' : v ≤ 1) : |u*v| ≤ C := by
    rw [abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv').trans hu
  have hq' : |q| ≤ 4*C := by
    calc
      _ = |(q-(q₀+q₁*s+q₂*s^2)) + (q₀+q₁*s+q₂*s^2)| := by rw [sub_add_cancel]
      _ ≤ C*1 + (C+C+C) := (abs_add_le _ _).trans (add_le_add
        (hq.trans (mul_le_mul_of_nonneg_left h31 hC'))
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add h₀ (small h₁ hs.1 hs.2))) (small h₂ h2 h21))))
      _ = _ := by ring
  have hp' : |1+a*s+b*s^2| ≤ 1+2*C := by
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      abs_one.le (small ha hs.1 hs.2))) (small hb h2 h21))).trans_eq ?_
    ring
  have e₁ : |(p-(1+a*s+b*s^2))*q| ≤ C*s^3*(4*C) := by
    rw [abs_mul]
    exact mul_le_mul hp hq' (abs_nonneg _) (mul_nonneg hC' h3)
  have e₂ : |(1+a*s+b*s^2)*(q-(q₀+q₁*s+q₂*s^2))| ≤ (1+2*C)*(C*s^3) := by
    rw [abs_mul]
    exact mul_le_mul hp' hq (abs_nonneg _) (by positivity)
  have e₃ : |(a*q₂+b*q₁+b*q₂*s)*s^3| ≤ 3*C^2*s^3 := by
    rw [abs_mul,abs_of_nonneg h3]
    refine mul_le_mul_of_nonneg_right ?_ h3
    have m {u v : ℝ} (hu : |u| ≤ C) (hv : |v| ≤ C) : |u*v| ≤ C^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul hu hv (abs_nonneg _) hC'
    have ms : |b*q₂*s| ≤ C^2 := by
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans (m hb h₂)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (m ha h₂) (m hb h₁))) ms)).trans_eq (by ring)
  calc
    _ = |(p-(1+a*s+b*s^2))*q + (1+a*s+b*s^2)*(q-(q₀+q₁*s+q₂*s^2)) +
        (a*q₂+b*q₁+b*q₂*s)*s^3| := by congr 1; ring
    _ ≤ C*s^3*(4*C) + (1+2*C)*(C*s^3) + 3*C^2*s^3 :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e₁ e₂)) e₃)
    _ = (9*C^2+C)*s^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hC]) h3

/-- The sensor has an expansion on the unit ball. -/
theorem cap_jet (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, ∃ f₀ f₁ f₂ : RealTest, ∀ {s : ℝ} (hs : 0 ≤ s), s ≤ 1 →
      ∀ {R : ℝ}, 1 ≤ R → Expansion R C s (cap hν t hs) f₀ f₁ f₂ := by
  obtain ⟨A,hA,h⟩ := gain_taylor hν
  obtain ⟨g₁,g₂,D,hD,hg⟩ := Sphere.Barrier.Taylor.flat 3
  let C := A + D + 1
  have hC : 1 ≤ C := by linarith only [hA,hD]
  have hC₀ := zero_lt_one.trans_le hC
  have hAC : A ≤ C := by linarith only [hD]
  have hDC : D ≤ C := by linarith only [hA]
  refine ⟨10*C^2,by nlinarith only [hC],fun t => ?_⟩
  obtain ⟨a,b,ha,hb,hp⟩ := h t
  let g₀ := flatTest 3 (s := 0) ⟨le_rfl,zero_le_one⟩
  let q₀ (x : Point 2) := g₀ ((2:ℝ) • x)
  let q₁ (x : Point 2) := g₁ ((2:ℝ) • x)/4
  let q₂ (x : Point 2) := g₂ ((2:ℝ) • x)/16
  let ρ (x : Point 2) := radius x^2/4
  have hz {x : Point 2} (hx : 1 < ‖x‖) : q₀ x = 0 ∧ q₁ x = 0 ∧ q₂ x = 0 := by
    have hn : 2 < ‖(2:ℝ) • x‖ := by rw [norm_smul,Real.norm_two]; linarith only [hx]
    have h₀ : g₀ ((2:ℝ) • x) = 0 := Probe.flat_far 3 _ _ hn
    obtain ⟨h₁,h₂⟩ := (hg (s := 0) ⟨le_rfl,zero_le_one⟩).1 _ hn
    exact ⟨h₀,by dsimp only [q₁]; rw [h₁,zero_div],by dsimp only [q₂]; rw [h₂,zero_div]⟩
  have hρ {x : Point 2} (hx : ‖x‖ ≤ 1) : ρ x ∈ Icc (0:ℝ) 1 := by
    refine ⟨quarter_nonneg x,?_⟩
    have hr : radius x ≤ 2 := (Collision.Ring.radius_le_two_norm x).trans (by linarith only [hx])
    have h₂ := pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) hr 2
    dsimp only [ρ]
    linarith only [h₂]
  have smooth (g : RealTest) (c : ℝ) : ContDiff ℝ ∞ (fun x : Point 2 => g ((2:ℝ) • x)/c) :=
    ((g.smooth ⊤).comp (contDiff_const_smul (2:ℝ))).div_const c
  have hs₀ : ContDiff ℝ ∞ q₀ := (g₀.smooth ⊤).comp (contDiff_const_smul (2:ℝ))
  have far {R : ℝ} (hR : 1 ≤ R) {x : Point 2} (hx : 2*R < ‖x‖) : 1 < ‖x‖ := by linarith only [hR,hx]
  let f₀ := pack (R := 1) q₀ hs₀ fun x hx => (hz (far le_rfl hx)).1
  let f₁ := pack (R := 1) (fun x => q₁ x + a*ρ x*q₀ x)
    ((smooth g₁ 4).add ((contDiff_const.mul quarter_smooth).mul hs₀)) fun x hx => by
      obtain ⟨h₀,h₁,_⟩ := hz (far le_rfl hx); rw [h₀,h₁,mul_zero,add_zero]
  let f₂ := pack (R := 1) (fun x => q₂ x + a*ρ x*q₁ x + b*ρ x^2*q₀ x)
    (((smooth g₂ 16).add ((contDiff_const.mul quarter_smooth).mul (smooth g₁ 4))).add
      ((contDiff_const.mul (quarter_smooth.pow 2)).mul hs₀)) fun x hx => by
      obtain ⟨h₀,h₁,h₂⟩ := hz (far le_rfl hx); rw [h₀,h₁,h₂,mul_zero,mul_zero,add_zero,add_zero]
  have b₀ (x : Point 2) : |q₀ x| ≤ 1 := by
    have h₀ := Probe.flat_window 3 (s := 0) ⟨le_rfl,zero_le_one⟩ |>.2 ((2:ℝ) • x)
    rw [abs_of_nonneg h₀]
    exact Probe.flat_small 3 le_rfl _ _
  have b₁ (x : Point 2) : |q₁ x| ≤ D := by
    have := ((hg (s := 0) ⟨le_rfl,zero_le_one⟩).2.1 ((2:ℝ) • x)).1
    dsimp only [q₁]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [this,abs_nonneg (g₁ ((2:ℝ) • x))]
  have b₂ (x : Point 2) : |q₂ x| ≤ D := by
    have := ((hg (s := 0) ⟨le_rfl,zero_le_one⟩).2.1 ((2:ℝ) • x)).2
    dsimp only [q₂]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    linarith only [this,abs_nonneg (g₂ ((2:ℝ) • x))]
  have m {c u v B : ℝ} (hc : |c| ≤ C) (hu : u ∈ Icc (0:ℝ) 1) (hv : |v| ≤ B) (hB : B ≤ C) :
      |c*u*v| ≤ C^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hu.1,sq]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hu.2).trans hc) (hv.trans hB)
      (abs_nonneg _) hC₀.le
  have hCC : C ≤ C^2 := by nlinarith only [hC]
  have h1C : (1:ℝ) ≤ C := hC
  refine ⟨f₀,f₁,f₂,fun {s} hs hs₁ {R} hR => ⟨⟨fun x hx => (hz (far hR hx)).1,fun x =>
    (b₀ x).trans (by nlinarith only [hC])⟩,⟨fun x hx => ?_,fun x => ?_⟩,⟨fun x hx => ?_,fun x => ?_⟩,
    ⟨fun x hx => ?_,fun x => ?_⟩⟩⟩
  · change q₁ x + a*ρ x*q₀ x = 0
    obtain ⟨h₀,h₁,_⟩ := hz (far hR hx); rw [h₀,h₁,mul_zero,add_zero]
  · change |q₁ x + a*ρ x*q₀ x| ≤ _
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact (abs_add_le _ _).trans ((add_le_add ((b₁ x).trans (hDC.trans hCC))
        (m (ha.trans hAC) (hρ hx) (b₀ x) h1C)).trans (by nlinarith only [hC]))
    · obtain ⟨h₀,h₁,_⟩ := hz hx; rw [h₀,h₁,mul_zero,add_zero,abs_zero]; positivity
  · change q₂ x + a*ρ x*q₁ x + b*ρ x^2*q₀ x = 0
    obtain ⟨h₀,h₁,h₂⟩ := hz (far hR hx); rw [h₀,h₁,h₂,mul_zero,mul_zero,add_zero,add_zero]
  · change |q₂ x + a*ρ x*q₁ x + b*ρ x^2*q₀ x| ≤ _
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have hr := hρ hx
      have hr₂ : ρ x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ hr.1 hr.2⟩
      exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
        ((b₂ x).trans (hDC.trans hCC)) (m (ha.trans hAC) hr (b₁ x) hDC)))
        (m (hb.trans hAC) hr₂ (b₀ x) h1C)).trans (by nlinarith only [hC]))
    · obtain ⟨h₀,h₁,h₂⟩ := hz hx
      rw [h₀,h₁,h₂,mul_zero,mul_zero,add_zero,add_zero,abs_zero]; positivity
  · change cap hν t hs x - q₀ x - s*(q₁ x + a*ρ x*q₀ x) -
      s^2*(q₂ x + a*ρ x*q₁ x + b*ρ x^2*q₀ x) = 0
    obtain ⟨h₀,h₁,h₂⟩ := hz (far hR hx)
    rw [cap_far hν hs t x (far hR hx),h₀,h₁,h₂]
    ring
  · change |cap hν t hs x - q₀ x - s*(q₁ x + a*ρ x*q₀ x) -
      s^2*(q₂ x + a*ρ x*q₁ x + b*ρ x^2*q₀ x)| ≤ _
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have hr := hρ hx
      have hs4 : s/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith only [hs₁]⟩
      have hflat := (hg hs4).2.2 ((2:ℝ) • x)
      have hc : cap hν t hs x = gain ν t (1+s*ρ x) * flatTest 3 hs4 ((2:ℝ) • x) := by
        rw [cap_apply,bend_small hs₁,side_small hs₁,flatTest_apply,chord,mul_div_assoc]
      have hq : |flatTest 3 hs4 ((2:ℝ) • x) - (q₀ x + q₁ x*s + q₂ x*s^2)| ≤ C*s^3 := by
        calc
          _ = |(flatTest 3 hs4 - g₀ - (s/4) • g₁ - (s/4)^2 • g₂) ((2:ℝ) • x)| := by
            congr 1
            change _ = flatTest 3 hs4 ((2:ℝ) • x) - g₀ ((2:ℝ) • x) - s/4*g₁ ((2:ℝ) • x) -
              (s/4)^2*g₂ ((2:ℝ) • x)
            dsimp only [q₀,q₁,q₂]
            ring
          _ ≤ D*(s/4)^3 := hflat
          _ ≤ C*s^3 := mul_le_mul hDC (pow_le_pow_left₀ hs4.1 (by linarith only [hs]) 3)
            (by positivity) hC₀.le
      have hy : s*ρ x ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hs hr.1,(mul_le_of_le_one_right hs hr.2).trans hs₁⟩
      have hp' : |gain ν t (1+s*ρ x) - (1+a*ρ x*s+b*ρ x^2*s^2)| ≤ C*s^3 := by
        calc
          _ = |gain ν t (1+s*ρ x) - (1+a*(s*ρ x)+b*(s*ρ x)^2)| := by congr 1; ring
          _ ≤ A*(s*ρ x)^3 := hp _ hy
          _ ≤ C*s^3 := mul_le_mul hAC (pow_le_pow_left₀ hy.1
            (mul_le_of_le_one_right hs hr.2) 3) (pow_nonneg hy.1 3) hC₀.le
      have hm {c u : ℝ} (hc : |c| ≤ A) (hu : u ∈ Icc (0:ℝ) 1) : |c*u| ≤ C := by
        rw [abs_mul,abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans (hc.trans hAC)
      have h := product hC ⟨hs,hs₁⟩ (hm ha hr) (hm hb ⟨sq_nonneg _,pow_le_one₀ hr.1 hr.2⟩)
        ((b₀ x).trans h1C) ((b₁ x).trans hDC) ((b₂ x).trans hDC) hp' hq
      rw [hc]
      refine Eq.trans_le ?_ h
      congr 1
      ring
    · obtain ⟨h₀,h₁,h₂⟩ := hz hx
      rw [cap_far hν hs t x hx,h₀,h₁,h₂]
      simp only [mul_zero,add_zero,sub_zero,abs_zero]
      positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
