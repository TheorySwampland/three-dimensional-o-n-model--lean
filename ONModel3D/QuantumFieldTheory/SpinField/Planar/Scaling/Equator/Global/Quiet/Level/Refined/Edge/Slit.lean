module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize around an empty point in the buffer, then invert to separate the two compressed slits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

def pocket (l b u : ℝ) := {z : ℂ |
  l ≤ z.re ∧ z.re ≤ 2*l ∧ |z.im-b| ≤ u*(l+|z.re|)}

def outside (l b u : ℝ) := {z : ℂ |
  (z.re ≤ (3/4)*l ∨ (9/4)*l ≤ z.re) ∧ |z.im-b| ≤ u*(l+|z.re|)}

def Local (G : Ground H) (u h : ℝ) : Prop :=
  ∀ (l b : ℝ), 0 < l → ∀ P Q Z, Changes (above b) (pocket l b u)
    (outside l b u) P Q Z → fare G P Q Z ≤ ENNReal.ofReal (rate h)

variable {l b u : ℝ}

def center (l b : ℝ) : ℂ := ⟨(7/8)*l,b⟩

theorem shifted (l b : ℝ) (z : ℂ) :
    (shift 1 l (center l b) z).re = l*z.re+(7/8)*l ∧
    (shift 1 l (center l b) z).im = l*z.im+b := by
  simp [shift,center]

theorem scaled_height (hl : 0 < l) (hu : 0 < u) (z : ℂ) (hz : 1/8 ≤ |z.re|)
    (he : |(shift 1 l (center l b) z).im-b| ≤ u*(l+|(shift 1 l (center l b) z).re|)) :
    |z.im| ≤ 16*u*|z.re| := by
  rw [(shifted _ _ _).1,(shifted _ _ _).2,add_sub_cancel_right,abs_mul,abs_of_pos hl] at he
  have hd : |l*z.re+7/8*l| ≤ l*|z.re|+7/8*l := by
    simpa only [abs_mul,abs_of_pos hl,abs_of_pos (by norm_num : (0:ℝ) < 7/8)]
      using abs_add_le (l*z.re) (7/8*l)
  apply le_of_mul_le_mul_left _ hl
  linarith only [he,mul_le_mul_of_nonneg_left hd hu.le,
    mul_le_mul_of_nonneg_left hz (mul_pos hu hl).le]

theorem chart_step (hl : 0 < l) (hu : 0 < u)
    (d : Changes (above b) (pocket l b u) (outside l b u) P Q Z) :
    Changes (above 0) (middle (16*u)) (tails (16*u))
      (shift 1 l (center l b) ⁻¹' P) (shift 1 l (center l b) ⁻¹' Q)
      (shift 1 l (center l b) ⁻¹' Z) := by
  have hc := shift_continuous 1 l (center l b)
  have ht := Corner.Chart.pull _ d (d.first.preimage hc) (d.second.preimage hc) (d.test.preimage hc)
  have he : shift 1 l (center l b) ⁻¹' above b = above 0 := by
    ext z
    change b < (shift _ _ _ z).im ↔ 0 < z.im
    rw [(shifted _ _ _).2,lt_add_iff_pos_left,mul_pos_iff_of_pos_left hl]
  rw [he] at ht
  refine ht.enlarge ?_ ?_
  · intro z hz
    obtain ⟨ha,hb,hd⟩ := hz
    rw [(shifted _ _ _).1] at ha hb
    have hr : 1/8 ≤ z.re := le_of_mul_le_mul_left (by linarith only [ha]) hl
    exact ⟨hr,le_of_mul_le_mul_left (by linarith only [hb]) hl,
      scaled_height hl hu z (hr.trans (le_abs_self _)) hd⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := hz
    rw [(shifted _ _ _).1] at ha
    have hr : z.re ≤ -(1/8) ∨ 11/8 ≤ z.re := by
      rcases ha with h|h
      · exact Or.inl (le_of_mul_le_mul_left (by linarith only [h]) hl)
      · exact Or.inr (le_of_mul_le_mul_left (by linarith only [h]) hl)
    refine ⟨hr,scaled_height hl hu z ?_ hb⟩
    rcases hr with h|h
    · linarith only [h,neg_le_abs z.re]
    · linarith only [h,le_abs_self z.re]

theorem local_step (N : Network G) (hS : RateStraight G) (hC : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Local G (C*h) h := by
  have hb := hS (x := 9/2) (y := -4) (a := 37/10) (b := 19/4)
    (c := 9*(16*C)) (ε := 1) (by norm_num) (by norm_num) (by norm_num) (by positivity) one_pos
  filter_upwards [hb,Ioo_mem_nhdsGT (by positivity : 0 < 1/8/(16*C))] with h ht hh
  have hp : 0 < C*h := mul_pos hC hh.1
  have hd : 16*(C*h) ≤ 1/8 := by rw [← mul_assoc]; exact ((lt_div_iff₀' (by positivity)).mp hh.2).le
  intro l b hl P Q Z d
  have he := chart_step hl hp d
  obtain ⟨h₀,h₁⟩ := N.invert he (by simp [above]) (by norm_num [middle]) (by norm_num [tails])
  rw [flip_above] at h₀
  rw [N.move 1 hl (center l b) d.first d.second d.test,h₁]
  rw [show 9*(16*C)*h = 9*(16*(C*h)) by ring,one_mul] at ht
  exact ht _ _ _ (h₀.enlarge (middle_slit (by positivity) hd) (tails_slit (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
