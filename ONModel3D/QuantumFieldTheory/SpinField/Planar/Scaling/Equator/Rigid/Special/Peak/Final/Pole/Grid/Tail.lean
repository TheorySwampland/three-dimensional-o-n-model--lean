module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Delta
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Ready
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Screen the remote part of the source against the exact single-spin probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {R s : ℝ}
open QFTInfra.Foundation (radius)
open Equator.Quiet.Sphere.Probe (transverse mean)


theorem radius_power {n k : ℕ} (hs : s ≤ (1/2:ℝ)^(80*n)) (hk : k ≤ 80) :
    s*((2:ℝ)^n)^k ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [← pow_mul,mul_comm n k]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (Nat.mul_le_mul_right n hk)) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

theorem radial_absorb {n : ℕ} (hn : 2 ≤ n) (hs : (1/2:ℝ)^(80*n+160) ≤ s) :
    ((2:ℝ)^n)^100/((2:ℝ)^n)^512 ≤ s^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 2)
  rw [← pow_mul,← pow_mul,← pow_mul,one_div,inv_pow,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem tail (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {K : ℝ} (hK : 0 < K) :
    ∃ H > (0:ℝ), ∃ n₀ N₀ : ℕ, ∀ {t r : ℝ} {n : ℕ}, N₀ ≤ Equator.Quiet.Profile.width t →
      Equator.Quiet.Profile.Ready ν (exposure hν hS) K t r →
      n₀ ≤ n → (2:ℝ)^n ≤ r → ∀ {F : ℝ} (hF : 0 < F), (2:ℝ)^n ≤ F →
      ∀ {s : ℝ} (hs : 0 < s), (1/2:ℝ)^(80*n+160) ≤ s → s ≤ (1/2:ℝ)^(80*n) →
      |center ν t (coeff ν t (front hν t hs.le hF)) -
        center ν t (coeff ν t (front hν t hs.le (R := (2:ℝ)^n) (by positivity)))| ≤ H*s^2 := by
  obtain ⟨δ,hδ,hfloor⟩ := front_floor hν
  obtain ⟨B,hB,htail⟩ := front_tail hν
  obtain ⟨E,hE,hen⟩ := tail_energy hν hS
  obtain ⟨C,r₀,hC,_,N₀,hc⟩ := (Equator.Quiet.Profile.cut hν hS 512).choose_spec.2 hK hδ
  obtain ⟨n₀,hn₀⟩ := pow_unbounded_of_one_lt (2*r₀) (one_lt_two (α := ℝ))
  obtain ⟨Q,hQ,hQ₀⟩ : ∃ Q : ℝ, Q = 2^82 ∧ 0 < Q := ⟨_,rfl,by positivity⟩
  let H := C*2^512*√(E*B^2*Q^5)
  have hH : 0 < H := by positivity
  refine ⟨H,hH,max 2 n₀,N₀,?_⟩
  intro t r n hN hready hn hnr F hF hfs s hs hl hu
  let R := (2:ℝ)^n
  have hR : 0 < R := by positivity
  let v := front hν t hs.le hR
  let q := front hν t hs.le hF
  have hw : Collision.Window (q-v) :=
    ⟨(front_window hν hs.le hF t).1.sub (front_window hν hs.le hR t).1,
      fun x => sub_nonneg.mpr (front_mono hν hs.le hR t hF hfs x)⟩
  have hz (x : Point 2) (hx : ‖x‖ ≤ R/2) : (q-v) x = 0 := by
    have hr : radius x ≤ R := (Collision.Ring.radius_le_two_norm x).trans (by linarith only [hx])
    change front hν t hs.le hF x - front hν t hs.le hR x = 0
    rw [front_eq hν hs.le hF t (hr.trans hfs),front_eq hν hs.le hR t hr,sub_self]
  have hrad : r₀ ≤ R/2 := by
    have := hn₀.le.trans (pow_le_pow_right₀ one_le_two (max_le_iff.mp hn).2)
    linarith only [this]
  have hcut' := hc (a := v) (b := q-v) hN hrad
    (fun k h h' => hready.1 k h (h'.trans (mul_le_mul_of_nonneg_right
      ((half_le_self hR.le).trans hnr) (Nat.cast_nonneg _))))
    (front_window hν hs.le hR t) hw (single_window t) (single_zero t) (count t)
    (hfloor t hs.le hR (radius_power hu (by decide))) hz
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
    (htail t hs.le hF hl₀ hsl x))
  have hsq : √(transverse (actual ν S t) 0 (q-v) (q-v)) ≤ √(E*B^2*Q^5)*R^100 := by
    refine (sqrt_le_sqrt hq).trans_eq ?_
    have hlR : (l:ℝ) = R^40*Q := by
      dsimp only [l,R]
      push_cast
      rw [pow_add,hQ,← pow_mul,mul_comm n 40]
    have he : E*B^2*(l:ℝ)^5 = E*B^2*Q^5*(R^100)^2 := by rw [hlR]; ring
    rw [he,sqrt_mul (by positivity),sqrt_sq (by positivity)]
  rw [center_eq hν hS t (front_window hν hs.le hF t),center_eq hν hS t (front_window hν hs.le hR t)]
  change |mean (actual ν S t) q (singleTest t) - mean (actual ν S t) v (singleTest t)| ≤ _
  rw [abs_of_nonneg hcut'.1]
  refine hcut'.2.trans ?_
  calc
    _ ≤ C/(R/2)^512*1*(√(E*B^2*Q^5)*R^100) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = H*(R^100/R^512) := by
      dsimp only [H]
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (radial_absorb (max_le_iff.mp hn).1 hl) hH.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
