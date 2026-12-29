module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Panel
public import UniqueCFT.Entropy.SweepContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A fixed-time slice lies on two circles. Neither center belongs
to the active strip, so orientation averaging removes all ties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Filter MeasureTheory

variable {p N t : ℝ} {j : End} {z : ℂ}

def axis (N t : ℝ) : ℂ := ⟨0,-(N*t)⟩

def far (p N t : ℝ) : ℂ :=
  ⟨N * (2*p - other p t*sin (tilt p)), N * (-depth p - other p t*cos (tilt p))⟩

private theorem locus {c : ℂ} {r : ℝ} (hN : 0 < N)
    (hr : r ≠ 0) {x : ℝ} (hx : |x| ≤ |r|/128)
    (h₁ : z.re - c.re = N*x) (h₂ : z.im - c.im = N*lift r x) :
    dist z c = N * |r| := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hN.le (abs_nonneg _))).mp
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    h₁,h₂,← sq,← sq,mul_pow,mul_pow,mul_pow,sq_abs,← mul_add,lift_sq hr hx]

theorem on_circle (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (ht : t ∈ range p j) (hx : z.re ∈ Ioo 0 (span p N)) (hy : roof p N t z.re = z.im) :
    dist z (axis N t) = N * |t| ∨ dist z (far p N t) = N * |other p t| := by
  have hv := normalized hN (Ioo_subset_Icc_self hx)
  unfold roof at hy
  rcases le_total (z.re/N) (meet p t) with h|h
  · left
    apply locus hN (hp.positive ht).ne' (front_valid hp hb ht hv)
    · simp [axis,mul_div_cancel₀ _ hN.ne']
    rw [profile_front h,front,pin,cos_zero,mul_one] at hy
    change z.im - -(N*t) = _
    linarith only [hy]
  right
  apply locus hN (back_ne hp ht) (back_valid hp hb ht hv)
  · dsimp [far]
    field_simp
    ring
  rw [profile_back hp ht h,back,pin] at hy
  dsimp [far]
  linarith only [hy]

theorem far_out (hp : Small p) (hN : 0 < N)
    (ht : t ∈ range p j) (hz : z ∈ Strip.window (span p N)) : z ≠ far p N t := by
  rintro rfl
  have hy := hz.2
  change |N*(-depth p - other p t*cos (tilt p))| < 8*(N*(2*p)) at hy
  rw [abs_mul,abs_of_pos hN,show 8*(N*(2*p)) = N*(16*p) by ring,
    mul_lt_mul_iff_right₀ hN] at hy
  have hq : 1/2* (1/2) ≤ |other p t * cos (tilt p)| := by
    rw [abs_mul]
    exact mul_le_mul (other_size hp ht).1 ((tilt_min hp).trans (le_abs_self _))
      (by norm_num) (abs_nonneg _)
  have hx := abs_lt.mp hy
  unfold depth at hx
  apply hq.not_gt
  apply abs_lt.mpr
  constructor <;> linarith only [hx.1,hx.2,hp.bound,hp.square,sq_nonneg p]

theorem untied (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (hz : z ∈ band p N j) : Anchor.Untied (band p N j) (clock p N j) z := by
  let u := clock p N j z
  have ht : u ∈ range p j := (hit hp hz).1
  have h₁ := ae_avoid_circle (z := z) (c := axis N u) (r := N * |u|)
    (fun h => hz.1.1.1.ne' (congrArg Complex.re h))
  have h₂ := ae_avoid_circle (r := N * |other p u|) (far_out hp hN ht hz.1)
  filter_upwards [h₁,h₂] with a ha ha' i hi hw he
  have h := (hit hp hw).2
  rw [he] at h
  exact (on_circle hp hb hN ht hw.1.1 h).elim (ha i hi) (ha' i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
