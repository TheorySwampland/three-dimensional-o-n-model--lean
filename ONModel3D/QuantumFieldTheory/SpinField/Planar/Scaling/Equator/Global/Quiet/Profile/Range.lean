module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Interpolate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reading at the pole for curvatures up to one. The part of the
source beyond the radius two to the n is screened when the curvature is
comparable to the power 80 n of one half. The expansions at successive
radii are then joined to one affine law with a quadratic error, on the
whole range of curvatures seen by the visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Response (mesh)
open Sphere
open Sphere.Probe (transverse mean)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {s t R L : ℝ}

/-- The cap counts at most a fixed multiple of its volume. -/
theorem cap_count (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) {s : ℝ} (hs : 0 ≤ s), side s ≤ 2*width t →
      Count t (cap hν t hs) (C/side s^3) := by
  obtain ⟨C,hC,h⟩ := cap_mass hν
  refine ⟨C,hC,fun t s hs hw z Ω => (h z t hs hw Ω).trans_eq (by ring)⟩

theorem side_small_width (hs : s ≤ 1) (t : ℝ) : side s ≤ 2*width t := by
  have h : (1:ℝ) ≤ width t := by exact_mod_cast width_pos t
  rw [side_small hs]
  linarith only [h]

/-- On the ball of radius R the source stays above a fixed level. -/
private theorem front_floor (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R), s*R^2 ≤ 1 →
      ∀ x : Point 2, ‖x‖ ≤ R/2 → δ ≤ front hν t hs hR x := by
  obtain ⟨C,hC,h⟩ := gain_bounds hν
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C⁻¹*(2^3)⁻¹,by positivity,fun t s R hs hR hsR x hx => ?_⟩
  have hr : radius x ≤ R := (Collision.Ring.radius_le_two_norm x).trans (by linarith only [hx])
  rw [front_eq hν hs hR t hr]
  refine le_trans ?_ (h t _ (chord_ge hs x)).1
  have hr₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) hr 2) hs
  have hc : chord s x ≤ 2 := by
    rw [chord]
    linarith only [hr₂,hsR,show 0 ≤ s*radius x^2 by positivity]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (chord_pos hs x) 3)
    (pow_le_pow_left₀ (chord_pos hs x).le hc 3)) (inv_pos.mpr hC').le

/-- The inverse square of the chord has fourth order at the curvature radius. -/
theorem chord_tail (hs : 0 ≤ s) {l : ℕ} (hl : 0 < l) (hsl : 4 ≤ s*(l:ℝ)^2) (x : Point 2) :
    (chord s x^2)⁻¹ ≤ 4*((1+‖x‖/l)^4)⁻¹ := by
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  let v := ‖x‖/l
  have hv : 0 ≤ v := by positivity
  have hx : ‖x‖ = v*l := (div_mul_cancel₀ _ hl'.ne').symm
  have hc : 1+v^2 ≤ chord s x := by
    have h₁ : ‖x‖^2 ≤ radius x^2 := pow_le_pow_left₀ (norm_nonneg x) (Collision.norm_le_radius x) 2
    have h₂ := mul_le_mul_of_nonneg_left h₁ hs
    have h₃ := mul_le_mul_of_nonneg_right hsl (sq_nonneg v)
    rw [hx] at h₂
    rw [chord]
    linarith only [h₂,h₃,show s*(v*l)^2 = s*(l:ℝ)^2*v^2 by ring]
  have hp : (1+v)^4 ≤ 4*(chord s x)^2 := by
    calc
      _ = ((1+v)^2)^2 := by ring
      _ ≤ (2*(1+v^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith only [sq_nonneg (1-v)]) 2
      _ = 4*(1+v^2)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num)
  change _ ≤ 4*((1+v)^4)⁻¹
  rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (pow_pos (chord_pos hs x) 2) (by positivity),
    one_mul]
  exact hp

/-- The tail of the source has fourth order at the curvature radius. -/
theorem front_tail (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R) {l : ℕ}, 0 < l →
      4 ≤ s*(l:ℝ)^2 → ∀ x, front hν t hs hR x ≤ C*((1+‖x‖/l)^4)⁻¹ := by
  obtain ⟨C,hC,h⟩ := gain_bounds hν
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C*4,by positivity,fun t s R hs hR l hl hsl x => ?_⟩
  rw [mul_assoc]
  exact (front_le hν hs hR t x).trans ((h t _ (chord_ge hs x)).2.trans
    (mul_le_mul_of_nonneg_left (chord_tail hs hl hsl x) hC'.le))

/-- What is needed on a visit: clear widths up to the radius r, and a steady unit nearby. -/
@[expose] def Ready (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε K : ℝ) (t r : ℝ) : Prop :=
  Clear ν ε K (width t) r ∧ ∀ l ∈ Icc 0 (log 2), Steady ν (t+l)

theorem reading_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {K : ℝ}, 0 < K → ∃ (A : ℝ) (n₀ N₀ : ℕ), 0 < A ∧
      ∀ {t r : ℝ} {n : ℕ} {far : ℝ → ℝ} (hfar : ∀ s, 0 < far s), N₀ ≤ width t → Ready ν ε K t r →
        n₀ ≤ n → (2:ℝ)^n ≤ r → (∀ s ∈ Ioc (0:ℝ) 1, (1/2:ℝ)^(80*n+160) ≤ s → 2^n ≤ far s) →
        Window (fun s => if hs : 0 < s then
          mean (actual ν S t) (front hν t hs.le (hfar s)) (cap hν t hs.le) else 0) A n := by
  obtain ⟨ε,hε,hcut⟩ := cut hν hS 262
  obtain ⟨δ,hδ,hfloor⟩ := front_floor hν
  obtain ⟨B,hB,htail⟩ := front_tail hν
  obtain ⟨E,hE,hen⟩ := tail_energy hν hS
  obtain ⟨D,hD,hcap⟩ := cap_count hν
  obtain ⟨T,hT,hcomp⟩ := compact_reading hν hS
  refine ⟨ε,hε,fun {K} hK => ?_⟩
  obtain ⟨C,r₀,hC,hr₀,N₀,hc⟩ := hcut hK hδ
  obtain ⟨n₀,hn₀⟩ := pow_unbounded_of_one_lt (2*r₀) (one_lt_two (α := ℝ))
  obtain ⟨Q,hQ,hQ₀⟩ : ∃ Q : ℝ, Q = 2^82 ∧ 0 < Q := ⟨_,rfl,by positivity⟩
  let H := C*2^262*D*√(E*B^2*Q^5)
  have hH : 0 < H := by positivity
  refine ⟨H+T,n₀,N₀,by positivity,?_⟩
  intro t r n far hfar hN hready hn hnr hf
  let R := (2:ℝ)^n
  have hR : 0 < R := by positivity
  have hR₁ : 1 ≤ R := one_le_pow₀ one_le_two
  obtain ⟨a,b,c,habc⟩ := hcomp t hR hR₁ hready.2
  refine ⟨a,b,c,fun s hl hu => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hl
  have hs₁ : s ≤ 1 := hu.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hhalf (k : ℕ) : (1/2:ℝ)^(k*n)*R^k = 1 := by
    dsimp only [R]
    rw [← pow_mul,mul_comm n k,← mul_pow]
    norm_num
  have hpow (k : ℕ) (hk : k ≤ 80) : s*R^k ≤ 1 := by
    calc
      _ ≤ (1/2:ℝ)^(80*n)*R^k := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ (1/2:ℝ)^(k*n)*R^k := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num)
        (by norm_num) (Nat.mul_le_mul_right n hk)) (by positivity)
      _ = 1 := hhalf k
  dsimp only
  rw [dite_eq_left hs]
  have h₁ := habc ⟨hs,hs₁⟩ (hpow 2 (by decide))
  let v := front hν t hs.le hR
  let q := front hν t hs.le (hfar s)
  have hfs : R ≤ far s := hf s ⟨hs,hs₁⟩ hl
  have hw : Collision.Window (q-v) :=
    ⟨(front_window hν hs.le (hfar s) t).1.sub (front_window hν hs.le hR t).1,
      fun x => sub_nonneg.mpr (front_mono hν hs.le hR t (hfar s) hfs x)⟩
  have hz (x : Point 2) (hx : ‖x‖ ≤ R/2) : (q-v) x = 0 := by
    have hr : radius x ≤ R := (Collision.Ring.radius_le_two_norm x).trans (by linarith only [hx])
    change front hν t hs.le (hfar s) x - front hν t hs.le hR x = 0
    rw [front_eq hν hs.le (hfar s) t (hr.trans hfs),front_eq hν hs.le hR t hr,sub_self]
  have hrad : r₀ ≤ R/2 := by
    have := hn₀.le.trans (pow_le_pow_right₀ one_le_two hn)
    linarith only [this]
  have hsd : side s ≤ 2*width t := side_small_width hs₁ t
  have hcut' := hc (a := v) (b := q-v) hN hrad
    (fun k h h' => hready.1 k h (h'.trans (mul_le_mul_of_nonneg_right
      ((half_le_self hR.le).trans hnr) (Nat.cast_nonneg _))))
    (front_window hν hs.le hR t) hw (cap_window hν hs.le t) (cap_far hν hs.le t) (hcap t hs.le hsd)
    (hfloor t hs.le hR (hpow 2 (by decide))) hz
  rw [add_sub_cancel] at hcut'
  let l : ℕ := 2^(40*n+82)
  have hl₀ : 0 < l := by positivity
  have hsl : 4 ≤ s*(l:ℝ)^2 := by
    have he : (1/2:ℝ)^(80*n+160)*(l:ℝ)^2 = 16 := by
      have hp : (l:ℝ)^2 = 2^(80*n+160)*2^4 := by
        dsimp only [l]
        push_cast
        rw [← pow_mul,← pow_add]
        congr 1
        ring
      rw [hp,← mul_assoc,← mul_pow]
      norm_num
    have := mul_le_mul_of_nonneg_right hl (sq_nonneg (l:ℝ))
    linarith only [this,he]
  have hq := hen t hw hB.le hl₀ (fun x => (sub_le_self _ ((front_window hν hs.le hR t).2 x)).trans
    (htail t hs.le (hfar s) hl₀ hsl x))
  have hsq : √(transverse (actual ν S t) 0 (q-v) (q-v)) ≤ √(E*B^2*Q^5)*R^100 := by
    refine (sqrt_le_sqrt hq).trans_eq ?_
    have hlR : (l:ℝ) = R^40*Q := by
      dsimp only [l,R]
      push_cast
      rw [pow_add,hQ,← pow_mul,mul_comm n 40]
    have he : E*B^2*(l:ℝ)^5 = E*B^2*Q^5*(R^100)^2 := by rw [hlR]; ring
    rw [he,sqrt_mul (by positivity),sqrt_sq (by positivity)]
  have hside : D/side s^3 ≤ D := div_le_self hD.le (one_le_pow₀ (one_le_two.trans (side_ge s)))
  have h₂ : |mean (actual ν S t) q (cap hν t hs.le) - mean (actual ν S t) v (cap hν t hs.le)| ≤
      H*(1/2:ℝ)^(161*n) := by
    rw [abs_of_nonneg hcut'.1]
    refine hcut'.2.trans ?_
    calc
      _ ≤ C/(R/2)^262*D*(√(E*B^2*Q^5)*R^100) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hside (by positivity)) hsq (sqrt_nonneg _)
          (by positivity)
      _ = H*(R^100/R^262) := by
        dsimp only [H]
        rw [div_pow]
        field_simp
      _ ≤ H*(1/2:ℝ)^(161*n) := by
        refine mul_le_mul_of_nonneg_left ?_ hH.le
        rw [div_le_iff₀ (by positivity)]
        calc
          R^100 ≤ R^101 := pow_le_pow_right₀ hR₁ (by decide)
          _ = ((1/2:ℝ)^(161*n)*R^161)*R^101 := by rw [hhalf,one_mul]
          _ = _ := by rw [mul_assoc,← pow_add]
  have h₃ : T*R^72*s^3 ≤ T*(1/2:ℝ)^(161*n) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    calc
      _ ≤ R^72*((1/2:ℝ)^(80*n))^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hu 3)
        (by positivity)
      _ = ((1/2:ℝ)^(72*n)*R^72)*(1/2:ℝ)^(168*n) := by
        have he : ((1/2:ℝ)^(80*n))^3 = (1/2:ℝ)^(72*n)*(1/2:ℝ)^(168*n) := by
          rw [← pow_mul,← pow_add]
          congr 1
          ring
        rw [he]
        ring
      _ ≤ _ := by
        rw [hhalf,one_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [add_mul]
  exact (abs_sub_le _ (mean (actual ν S t) v (cap hν t hs.le)) _).trans (add_le_add h₂ (h₁.trans h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
