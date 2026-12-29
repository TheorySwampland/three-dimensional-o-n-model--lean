module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Local
import Mathlib.Tactic.Ring

/-! The round cutoff loses a nonnegative compact source under curvature.
Its first two coefficients and cubic remainder fit the same local bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical Real Set Metric
open QFTInfra.Foundation (Point radius)

variable {Δ s R : ℝ}

private theorem round_at_zero_le (hR : 0 < R) (x : Point 2) :
    roundTest Δ (s := 0) le_rfl hR x ≤ 1 :=
  (roundTest_le Δ le_rfl hR x).trans_eq (by simp [Probe.base])

private theorem roundTerm_local (hR : 0 < R) (hR₁ : 1 ≤ R) {k : ℕ} (hk : k ≤ 3) :
    Local R (|roundCoeff Δ k| * R^6) (-(roundTermTest Δ hR k)) := by
  constructor
  · intro x hx
    have he := roundTest_zero Δ le_rfl hR (hx.le.trans (Collision.norm_le_radius x))
    simp [roundTermTest_apply,roundTerm,he]
  · intro x
    rw [neg_apply,roundTermTest_apply,abs_neg,roundTerm]
    by_cases hx : radius x ≤ 2*R
    · have hρ : 0 ≤ radius x^2/4 := by positivity
      have hr : radius x^2/4 ≤ R^2 := by
        have hn : 0 ≤ radius x := sqrt_nonneg _
        have hh : radius x^2 ≤ (2*R)^2 := pow_le_pow_left₀ hn hx 2
        nlinarith only [hh]
      have hp : (radius x^2/4)^k ≤ R^6 := by
        refine (pow_le_pow_left₀ hρ hr k).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ hR₁ (by omega)
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hρ _),
        abs_of_nonneg ((roundTest_window Δ le_rfl hR).2 x),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (pow_nonneg hρ _) (round_at_zero_le hR x)).trans hp) (abs_nonneg _)
    · rw [roundTest_zero Δ le_rfl hR (le_of_not_ge hx),mul_zero,abs_zero]
      positivity

theorem round_shape (hd : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {R : ℝ} (hR : 0 < R), 1 ≤ R → ∃ u₁ u₂ : RealTest,
      ∀ {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1),
        Expansion R (D*R^6) s (roundTest Δ (s := 0) le_rfl hR - roundTest Δ hs.1 hR) 0 u₁ u₂ := by
  let B := |∏ j ∈ Finset.range 3, (Δ-3-(j:ℝ))|
  let D := max 1 (max B (max |roundCoeff Δ 1| |roundCoeff Δ 2|))
  have hD : 1 ≤ D := le_max_left _ _
  have hB : B ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₁ : |roundCoeff Δ 1| ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD₂ : |roundCoeff Δ 2| ≤ D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨D,hD,fun {R} hR hR₁ => ⟨-(roundTermTest Δ hR 1),-(roundTermTest Δ hR 2),
    fun {s} hs => ⟨Local.zero _ (by positivity),?_,?_,⟨?_,?_⟩⟩⟩⟩
  · exact (roundTerm_local hR hR₁ (by decide)).mono
      (mul_le_mul_of_nonneg_right hD₁ (by positivity))
  · exact (roundTerm_local hR hR₁ (by decide)).mono
      (mul_le_mul_of_nonneg_right hD₂ (by positivity))
  · intro x hx
    have he := hx.le.trans (Collision.norm_le_radius x)
    simp [sub_apply,smul_apply,smul_eq_mul,roundTermTest_apply,roundTerm,
      roundTest_zero Δ le_rfl hR he,roundTest_zero Δ hs.1 hR he]
  · intro x
    have hp : (∑ k ∈ Finset.range (2+1), s^k*roundTerm Δ hR k x) =
        roundTest Δ (s := 0) le_rfl hR x + s*roundTerm Δ hR 1 x + s^2*roundTerm Δ hR 2 x := by
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
      simp [roundTerm_zero]
    have he :
        ((roundTest Δ (s := 0) le_rfl hR - roundTest Δ hs.1 hR) - 0 -
          s • (-(roundTermTest Δ hR 1)) - s^2 • (-(roundTermTest Δ hR 2))) x =
        -(roundTest Δ hs.1 hR x - ∑ k ∈ Finset.range (2+1), s^k*roundTerm Δ hR k x) := by
      rw [hp]
      simp [sub_apply,smul_apply,smul_eq_mul,roundTermTest_apply]
      ring
    have hbd : roundTaylorBound Δ s R 2 = B*R^6*s^3/2 := by
      have hexp : Δ-3-((2+1:ℕ):ℝ) ≤ 0 := by norm_num; linarith only [hd.2]
      unfold roundTaylorBound
      rw [max_eq_right hexp,rpow_zero,mul_one,mul_pow,← pow_mul]
      norm_num [B]
      ring
    rw [he, abs_neg]
    refine (roundTest_expansion Δ 2 hs.1 hR x).trans ?_
    have hB₀ : 0 ≤ B := abs_nonneg _
    have hs₀ := hs.1
    by_cases hx : x ∈ closedBall (0:Point 2) (2*R)
    · rw [indicator_of_mem hx,hbd]
      exact (div_le_self (by positivity) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity))
    · rw [indicator_of_notMem hx]
      positivity

theorem round_segment (hd : Δ ∈ Ioo (0:ℝ) (3/2)) (hR : 0 < R) (hs : 0 ≤ s) :
    let q := roundTest Δ (s := 0) le_rfl hR
    let u := q-roundTest Δ hs hR
    Collision.Window u ∧ ∀ t ∈ Icc (-1:ℝ) 0, Collision.Window (q+t • u) ∧ Local R 1 (q+t • u) := by
  intro q u
  have hq : Collision.Window q := roundTest_window _ _ _
  have hq' : Collision.Window (roundTest Δ hs hR) := roundTest_window _ _ _
  have hu (x : Point 2) : 0 ≤ u x := by
    change 0 ≤ q x - roundTest Δ hs hR x
    apply sub_nonneg.mpr
    dsimp only [q]
    rw [roundTest_apply,roundTest_apply,show Probe.base Δ 0 x = 1 by simp [Probe.base]]
    apply mul_le_mul_of_nonneg_right _ (smoothTransition.nonneg _)
    unfold Probe.base
    exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (by linarith only [hd.2])
  have huc : HasCompactSupport ⇑u := hq.1.sub hq'.1
  refine ⟨⟨huc,hu⟩,fun t ht => ?_⟩
  have hp (x : Point 2) : 0 ≤ (q+t • u) x := by
    rw [add_apply,smul_apply,smul_eq_mul]
    exact (show 0 ≤ q x + (-1:ℝ)*u x by
      simpa [u,sub_apply] using hq'.2 x).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.1 (hu x)))
  refine ⟨⟨hq.1.add huc.smul_left,hp⟩,⟨?_,?_⟩⟩
  · intro x hx
    have he := hx.le.trans (Collision.norm_le_radius x)
    simp [q,u,add_apply,sub_apply,smul_apply,smul_eq_mul,
      roundTest_zero Δ le_rfl hR he,roundTest_zero Δ hs hR he]
  · intro x
    rw [abs_of_nonneg (hp x),add_apply,smul_apply,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ht.2 (hu x))).trans
      (round_at_zero_le hR x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
