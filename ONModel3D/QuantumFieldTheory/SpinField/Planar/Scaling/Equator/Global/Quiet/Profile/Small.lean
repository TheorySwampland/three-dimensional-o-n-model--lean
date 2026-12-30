module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Range
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reading at the pole is positive and bounded, and below curvature
one it is affine up to a quadratic error. Division by the volume of the
cap preserves this. The constants depend on the level and the ceiling of
the pressure comparison only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Response (mesh)
open Sphere
open Sphere.Probe (transverse mean zero_window lattice_response)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {s t R : ℝ}

/-- Tilted reading of the cap in the source cut off at the radius R. -/
def pole (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (t : ℝ) (R : ℝ → ℝ)
    (hR : ∀ s, 0 < R s) (s : ℝ) : ℝ :=
  if hs : 0 < s then mean (actual ν S t) (front hν t hs.le (hR s)) (cap hν t hs.le) else 0

/-- Volume of the cap on the sphere, in flat units. -/
def capVolume (s : ℝ) : ℝ := (side s^3)⁻¹ * flatMass (bend s)

theorem capVolume_pos (hs : 0 ≤ s) : 0 < capVolume s :=
  mul_pos (inv_pos.mpr (pow_pos (side_pos s) 3)) (flatMass_pos (bend_mem hs))

theorem mean_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    {a f : RealTest} (ha : Collision.Window a) (hf : Collision.Window f) :
    0 ≤ mean (actual ν S t) a f := by
  have h := (lattice_response hν hS (fieldUnit ν t) (mesh (width t)) zero_window ha hf).1
  rw [zero_add] at h
  change 0 ≤ mean (actual ν S t) a f - mean (actual ν S t) 0 f at h
  rwa [mean_zero hν hS t hf,sub_zero] at h

/-- The reading divided by the volume of the cap is bounded for every curvature. -/
theorem pole_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {t s : ℝ} {R : ℝ → ℝ} (hR : ∀ s, 0 < R s), N₀ ≤ width t →
      0 < s → side s ≤ 2*width t →
      0 ≤ pole hν S t R hR s ∧ pole hν S t R hR s ≤ C*capVolume s := by
  obtain ⟨B,hB,hg⟩ := gain_bounds hν
  obtain ⟨C,hC,N₀,h⟩ := upper_reading hν hS (zero_le_one.trans hB)
  obtain ⟨D,hD,hc⟩ := cap_count hν
  obtain ⟨m,hm,hl⟩ := flatMass_lower
  refine ⟨C*D/m,by positivity,N₀,fun {t s R} hR hN hs hw => ?_⟩
  rw [pole,dite_eq_left hs]
  refine ⟨mean_nonneg hν hS t (front_window hν hs.le (hR s) t) (cap_window hν hs.le t),?_⟩
  refine (h hN (front_window hν hs.le (hR s) t) (cap_window hν hs.le t) (fun x _ =>
    (front_le hν hs.le (hR s) t x).trans ((hg t _ (chord_ge hs.le x)).2.trans
      (mul_le_of_le_one_right (zero_le_one.trans hB)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (chord_ge hs.le x)))))) (cap_far hν hs.le t)
    (hc t hs.le hw)).trans ?_
  have hsd := side_pos s
  rw [capVolume]
  calc
    _ = C*D/m*((side s^3)⁻¹*m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl _ (bend_mem hs.le))
      (by positivity)) (by positivity)

private theorem inverse_volume : ∃ p q D : ℝ, 0 ≤ D ∧ ∀ s ∈ Ioc (0:ℝ) 1,
    |(capVolume s)⁻¹ - (p+q*s)| ≤ D*s^2 := by
  obtain ⟨x,z,D,hD,h⟩ := Sphere.Barrier.Taylor.divide 1 0 le_rfl
  refine ⟨8*x,2*z,D,hD,fun s hs => ?_⟩
  have hb : s/4 ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hm := flatMass_pos hb
  have he := h (y := (flatMass (s/4))⁻¹) hb (by
    rw [inv_mul_cancel₀ hm.ne']; simp)
  have hv : (capVolume s)⁻¹ = 8*(flatMass (s/4))⁻¹ := by
    rw [capVolume,side_small hs.2,bend_small hs.2,mul_inv,inv_inv]
    norm_num
  rw [hv,show 8*(flatMass (s/4))⁻¹ - (8*x+2*z*s) = 8*((flatMass (s/4))⁻¹ - (x+z*(s/4))) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith only [he,mul_nonneg hD (sq_nonneg s),show D*(s/4)^2 = D*s^2/16 by ring]

private theorem product {a b p q C D u v s : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : s ∈ Ioc (0:ℝ) 1)
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hu : |u-(a+b*s)| ≤ C*s^2) (hv : |v-(p+q*s)| ≤ D*s^2) :
    |u*v - (a*p+(b*p+a*q)*s)| ≤ C*(|p|+2*|q|+3*D)*s^2 := by
  have h2 := sq_nonneg s
  have h21 : s^2 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hv' : |v| ≤ |p|+|q|+D := by
    calc
      _ = |(v-(p+q*s))+(p+q*s)| := by rw [sub_add_cancel]
      _ ≤ D*1 + (|p| + |q| * 1) := (abs_add_le _ _).trans (add_le_add
        (hv.trans (mul_le_mul_of_nonneg_left h21 hD)) ((abs_add_le _ _).trans (add_le_add le_rfl (by
          rw [abs_mul,abs_of_pos hs.1]
          exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)))))
      _ = _ := by ring
  have hl : |a+b*s| ≤ 2*C := by
    refine (abs_add_le _ _).trans ((add_le_add ha ?_).trans_eq (two_mul C).symm)
    rw [abs_mul,abs_of_pos hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans hb
  have e₁ : |(u-(a+b*s))*v| ≤ C*s^2*(|p|+|q|+D) := by
    rw [abs_mul]; exact mul_le_mul hu hv' (abs_nonneg _) (mul_nonneg hC h2)
  have e₂ : |(a+b*s)*(v-(p+q*s))| ≤ 2*C*(D*s^2) := by
    rw [abs_mul]; exact mul_le_mul hl hv (abs_nonneg _) (by positivity)
  have e₃ : |b*q*s^2| ≤ C*|q| * s^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) h2
  calc
    _ = |(u-(a+b*s))*v + (a+b*s)*(v-(p+q*s)) + b*q*s^2| := by congr 1; ring
    _ ≤ C*s^2*(|p|+|q|+D) + 2*C*(D*s^2) + C*|q| * s^2 :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e₁ e₂)) e₃)
    _ = _ := by ring

/-- One affine law on the whole range of curvatures from the depth of the visit up to one. -/
theorem pole_affine (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {K : ℝ}, 0 < K → ∃ (C : ℝ) (n₀ N₀ : ℕ), 0 < C ∧
      ∀ {t r : ℝ} {n₁ : ℕ} {R : ℝ → ℝ} (hR : ∀ s, 0 < R s), N₀ ≤ width t → Ready ν ε K t r →
        n₀ ≤ n₁ → (2:ℝ)^n₁ ≤ r → (∀ s ∈ Ioc (0:ℝ) 1, 2^n₁ ≤ R s) →
        ∃ a b : ℝ, |a| ≤ C ∧ |b| ≤ C ∧ ∀ s : ℝ, (1/2:ℝ)^(80*n₁+160) ≤ s → s ≤ 1 →
          |pole hν S t R hR s/capVolume s - (a+b*s)| ≤ C*s^2 := by
  obtain ⟨ε,hε,h⟩ := reading_window hν hS
  obtain ⟨U,hU,N₁,hup⟩ := pole_le hν hS
  obtain ⟨V,hV,hvol⟩ := Sphere.Barrier.Taylor.flatMass_upper
  obtain ⟨p,q,D,hD,hinv⟩ := inverse_volume
  refine ⟨ε,hε,fun {K} hK => ?_⟩
  obtain ⟨A,n₀,N₀,hA,hw⟩ := h hK
  obtain ⟨C,hC,hi⟩ := interpolate (K := A+U*V) (by positivity) n₀
  let E := C*(|p|+2*|q|+3*D)
  let G := C*(|p|+|q|)
  have hE : 0 ≤ E := by positivity
  have hG : 0 ≤ G := by positivity
  refine ⟨E+G+1,n₀,max N₀ N₁,by positivity,?_⟩
  intro t r n₁ R hR hN hready hn hnr hfar
  obtain ⟨hN₀,hN₁⟩ := max_le_iff.mp hN
  have hbound (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) : |pole hν S t R hR s| ≤ A+U*V := by
    obtain ⟨h₀,h₁⟩ := hup hR hN₁ hs (side_small_width hs₁ t)
    rw [abs_of_nonneg h₀]
    refine h₁.trans ((mul_le_mul_of_nonneg_left ?_ hU.le).trans (le_add_of_nonneg_left hA.le))
    have hb := bend_mem hs.le
    rw [capVolume]
    exact (mul_le_of_le_one_left (flatMass_pos hb).le (inv_le_one_of_one_le₀
      (one_le_pow₀ (one_le_two.trans (side_ge s))))).trans (hvol _ hb)
  obtain ⟨a,b,ha,hb,hab⟩ := hi hn hbound fun n h₁ h₂ => by
    obtain ⟨a,b,c,he⟩ := hw (far := R) hR hN₀ hready h₁
      ((pow_le_pow_right₀ one_le_two h₂).trans hnr)
      (fun s hs _ => (pow_le_pow_right₀ one_le_two h₂).trans (hfar s hs))
    exact ⟨a,b,c,fun s hl hu => (he s hl hu).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))⟩
  have hap {c d : ℝ} (hc : |c| ≤ C) : |c*d| ≤ C*|d| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  refine ⟨a*p,b*p+a*q,?_,?_,fun s hl hu => ?_⟩
  · have := hap (d := p) ha
    have hq := mul_nonneg hC.le (abs_nonneg q)
    dsimp only [G]
    linarith only [this,hE,hq,mul_add C |p| |q|]
  · have := (abs_add_le (b*p) (a*q)).trans (add_le_add (hap hb) (hap ha))
    dsimp only [G]
    linarith only [this,hE,mul_add C |p| |q|]
  · have hs : 0 < s := lt_of_lt_of_le (by positivity) hl
    rw [div_eq_mul_inv]
    refine (product hC.le hD ⟨hs,hu⟩ ha hb (hab s hl hu) (hinv s ⟨hs,hu⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hG]) (sq_nonneg s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
