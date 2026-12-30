module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Moving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed curvature the source beyond a large radius has small
zero-field energy, uniformly in the length and in the outer cutoff. The
reading at the pole is therefore determined by the source in a ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Response (mesh)
open Sphere
open Sphere.Probe (transverse mean lattice_response)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

/-- A weighted form of the Cauchy inequality for the zero-field pairing. -/
theorem pair_young (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    (f g : RealTest) {e : ℝ} (he : 0 < e) : transverse (actual ν S t) 0 f g ≤
      e*transverse (actual ν S t) 0 f f + e⁻¹*transverse (actual ν S t) 0 g g := by
  have hr := actual_regular hν hS t
  have hi (h : RealTest) : Integrable (fun ω : Field 2 =>
      ω (componentTest 1 h) * ω (componentTest 1 h)) (actual ν S t).toMeasure := by
    simpa only [sq] using Stress.Shear.Net.Law.integrable_power hr.products (componentTest 1 h) 2
  have hle (ω : Field 2) : |ω (componentTest 1 f) * ω (componentTest 1 g)| ≤
      e*(ω (componentTest 1 f) * ω (componentTest 1 f)) +
        e⁻¹*(ω (componentTest 1 g) * ω (componentTest 1 g)) := by
    let u := ω (componentTest 1 f)
    let v := ω (componentTest 1 g)
    have h₁ : 0 ≤ e*(u-e⁻¹*v)^2 := by positivity
    have h₂ : 0 ≤ e*(u+e⁻¹*v)^2 := by positivity
    have h₃ : e*(u-e⁻¹*v)^2 = e*(u*u)+e⁻¹*(v*v)-2*(u*v) := by field_simp; ring
    have h₄ : e*(u+e⁻¹*v)^2 = e*(u*u)+e⁻¹*(v*v)+2*(u*v) := by field_simp; ring
    have h₅ : 0 ≤ e*(u*u)+e⁻¹*(v*v) := by
      have := mul_nonneg he.le (mul_self_nonneg u)
      have := mul_nonneg (inv_pos.mpr he).le (mul_self_nonneg v)
      positivity
    change |u*v| ≤ e*(u*u)+e⁻¹*(v*v)
    exact abs_le.mpr ⟨by linarith only [h₂,h₄,h₅],by linarith only [h₁,h₃,h₅]⟩
  have hs := ((hi f).const_mul e).add ((hi g).const_mul e⁻¹)
  rw [Probe.transverse_zero,Probe.transverse_zero,Probe.transverse_zero,← integral_const_mul,
    ← integral_const_mul,← integral_add ((hi f).const_mul e) ((hi g).const_mul e⁻¹)]
  refine integral_mono (hs.mono' ?_ (.of_forall hle)) hs fun ω => (le_abs_self _).trans (hle ω)
  exact ((continuous_eval_const _).mul (continuous_eval_const _)).aestronglyMeasurable

theorem tail_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {s e : ℝ}
    (hs : 0 < s) (he : 0 < e) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (t : ℝ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R),
      r₀ ≤ r → r ≤ R →
      mean (actual ν S t) (front hν t hs.le hR) (cap hν t hs.le) -
        mean (actual ν S t) (front hν t hs.le hr) (cap hν t hs.le) ∈ Icc 0 e := by
  obtain ⟨C,hC,hdec⟩ := gain_decay hν
  obtain ⟨B,hB,hg⟩ := gain_bounds hν
  obtain ⟨E,hE,hen⟩ := tail_energy hν hS
  have hC' := zero_lt_one.trans_le hC
  have hB' := zero_lt_one.trans_le hB
  obtain ⟨l,hl⟩ := exists_nat_ge (max 1 (4/s))
  have hl₁ : (1:ℝ) ≤ l := (le_max_left _ _).trans hl
  have hl₀ : 0 < l := by exact_mod_cast hl₁
  have hsl : 4 ≤ s*(l:ℝ)^2 := by
    have h := (div_le_iff₀' hs).mp ((le_max_right 1 (4/s)).trans hl)
    nlinarith only [h,hl₁,hs]
  let U := E*(16*B)^2
  have hU : 0 < U := by positivity
  let d := e/(2*U)
  have hd : 0 < d := by positivity
  let V := d⁻¹*(E*(C*4)^2*(l:ℝ)^5)
  have hV : 0 < V := by positivity
  have hlim : Tendsto (fun r : ℝ => V*(s*r^2/4)^(-(1/2):ℝ)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun r : ℝ => s*r^2/4) atTop atTop :=
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop hs).atTop_div_const (by norm_num)
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp h₁ |>.const_mul V
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds (half_pos he)))
  refine ⟨max r₀ 1,lt_max_of_lt_right one_pos,fun t r R hr hR h₁ h₂ => ?_⟩
  let q := front hν t hs.le hR
  let v := front hν t hs.le hr
  let f := cap hν t hs.le
  have hw : Collision.Window (q-v) := sub_window (front_window hν hs.le hr t)
    (front_window hν hs.le hR t) (front_mono hν hs.le hr t hR h₂)
  have hf : Collision.Window f := cap_window hν hs.le t
  obtain ⟨hlow,hup₁,hup₂⟩ := lattice_response hν hS (fieldUnit ν t) (mesh (width t))
    (front_window hν hs.le hr t) hw hf
  rw [add_sub_cancel] at hlow hup₁ hup₂
  refine ⟨hlow,(hup₁.trans hup₂).trans ((pair_young hν hS t f (q-v) hd).trans ?_)⟩
  let A := C*4*(s*r^2/4)^(-(1/4):ℝ)
  have hrs : 0 < s*r^2/4 := by positivity
  have hb (x : Point 2) : (q-v) x ≤ A*((1+‖x‖/l)^4)⁻¹ := by
    by_cases hx : radius x ≤ r
    · have hz : (q-v) x = 0 := by
        change front hν t hs.le hR x - front hν t hs.le hr x = 0
        rw [front_eq hν hs.le hR t (hx.trans h₂),front_eq hν hs.le hr t hx,sub_self]
      rw [hz]
      positivity
    · have hc : s*r^2/4 ≤ chord s x := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (not_le.mp hx).le 2) hs.le
        rw [chord]
        linarith only [this]
      have hcp := chord_pos hs.le x
      calc
        _ ≤ gain ν t (chord s x) := (sub_le_self _ ((front_window hν hs.le hr t).2 x)).trans
          (front_le hν hs.le hR t x)
        _ ≤ C*chord s x^(-(9/4):ℝ) := hdec t _ (chord_ge hs.le x)
        _ = C*(chord s x^(-(1/4):ℝ)*(chord s x^2)⁻¹) := by
          rw [show (chord s x^2)⁻¹ = chord s x^(-2:ℝ) by rw [rpow_neg hcp.le]; norm_cast,
            ← rpow_add hcp]
          norm_num
        _ ≤ C*((s*r^2/4)^(-(1/4):ℝ)*(4*((1+‖x‖/l)^4)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (chord_tail hs.le hl₀ hsl x)
            (by positivity) (by positivity)) hC'.le
          exact rpow_le_rpow_of_nonpos hrs hc (by norm_num)
        _ = _ := by dsimp only [A]; ring
  have hcap (x : Point 2) : f x ≤ 16*B*((1+‖x‖/(1:ℕ))^4)⁻¹ := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have hp : (1+‖x‖/(1:ℕ))^4 ≤ 16 := by
        calc
          _ ≤ (2:ℝ)^4 := pow_le_pow_left₀ (by positivity) (by
            rw [Nat.cast_one,div_one]; linarith only [hx]) 4
          _ = _ := by norm_num
      have hi : (1/16:ℝ) ≤ ((1+‖x‖/(1:ℕ))^4)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) hp
      calc
        _ ≤ B := (cap_le hν hs.le t x).trans ((hg t _ (chord_ge hs.le x)).2.trans
          (mul_le_of_le_one_right hB'.le (inv_le_one_of_one_le₀ (one_le_pow₀ (chord_ge hs.le x)))))
        _ = 16*B*(1/16) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
    · rw [cap_far hν hs.le t x hx]
      positivity
  have e₁ := hen t hf (by positivity) one_pos hcap
  have e₂ := hen t hw (by positivity) hl₀ hb
  have hA : A^2 = (C*4)^2*(s*r^2/4)^(-(1/2):ℝ) := by
    dsimp only [A]
    rw [mul_pow,← rpow_natCast (_^_),← rpow_mul hrs.le]
    norm_num
  calc
    _ ≤ d*U + d⁻¹*(E*A^2*(l:ℝ)^5) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (e₁.trans_eq ?_) hd.le)
        (mul_le_mul_of_nonneg_left e₂ (inv_pos.mpr hd).le)
      dsimp only [U]
      push_cast
      ring
    _ = e/2 + V*(s*r^2/4)^(-(1/2):ℝ) := by
      rw [hA]
      congr 1
      · dsimp only [d]; field_simp
      · dsimp only [V]; ring
    _ ≤ e/2+e/2 := add_le_add le_rfl (hr₀ r ((le_max_left ..).trans h₁))
    _ = e := add_halves e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
