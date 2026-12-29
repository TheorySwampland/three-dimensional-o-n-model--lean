module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice
import Mathlib.Tactic.Linarith

/-! On bounded windows, motion in angle, displacement and spacing
can be represented by a uniformly small perturbation of the plane lattice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Set Metric UniqueCFT.Entropy
open Critical (Spacing)
open UniqueCFT.Entropy.Sweep
open Recovery.Plane.Contact (planePosition)
open scoped Topology

private theorem planePosition_eq (b : Spacing) (x : Sweep.Site) :
    planePosition b x = b.val • embed x := by
  apply Complex.ext
  · change b.val * (x 0 : ℝ) = (b.val • embed x).re
    rw [Complex.smul_re,embed_re,smul_eq_mul]
  · change b.val * (x 1 : ℝ) = (b.val • embed x).im
    rw [Complex.smul_im,embed_im,smul_eq_mul]

private theorem mem_magnify_rotation {N : ℝ} (hN : N ≠ 0) {a : Circle} {F : Set ℂ} {z : ℂ} :
    z ∈ magnify N (rotation a '' F) ↔ (rotation a).symm (N⁻¹ • z) ∈ F := by
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa only [inv_smul_smul₀ hN,LinearIsometryEquiv.symm_apply_apply] using hy
  · intro hz
    exact ⟨_,⟨_,hz,rfl⟩,by simp only [LinearIsometryEquiv.apply_symm_apply,smul_inv_smul₀ hN]⟩

/-- Use the displaced and rotated grid within a fixed cutoff. Its bounded
window selections agree with those of the perturbed position rule. -/
theorem pose {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {ω : ℕ → Circle × ℂ}
    (hω : ∀ n, (ω n).2 ∈ cell) {a : Circle} (ha : Tendsto (fun n => (ω n).1) atTop (𝓝 a))
    {b : ℕ → Spacing} (hb : Tendsto (fun n => (b n).val * Real.exp (t n)) atTop (𝓝 1))
    {R : ℝ} (hR : 0 < R) :
    ∃ p : ℕ → Sweep.Site → ℂ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (b n) x) ≤ e n) ∧
      (∀ᶠ n in atTop, ∀ F : Set ℂ, F ⊆ closedBall 0 R →
        p n ⁻¹' F = (↑(sites t ω (rotation a '' F) n) : Set Sweep.Site)) := by
  let N (n : ℕ) := Real.exp (t n)
  let c (n : ℕ) := (b n).val * N n
  let d (n : ℕ) := 2 * (N n)⁻¹
  let θ (n : ℕ) := ‖(a : ℂ) - ((ω n).1 : ℂ)‖
  let K := 3*R + 4
  let u (n : ℕ) (x : Sweep.Site) := (N n)⁻¹ • embed x
  let v (n : ℕ) (x : Sweep.Site) := (N n)⁻¹ • position (ω n) x
  let z (n : ℕ) (x : Sweep.Site) := (rotation a).symm (v n x)
  let p (n : ℕ) (x : Sweep.Site) := if ‖u n x‖ ≤ K then z n x else planePosition (b n) x
  let e (n : ℕ) := d n + θ n * K + |1-c n| * K
  have hN (n : ℕ) : 0 < N n := Real.exp_pos _
  have hK : 0 < K := by dsimp [K]; linarith only [hR]
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,N,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp ht)).const_mul (2 : ℝ)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have hc : Continuous (fun a : Circle => (a : ℂ)) := continuous_subtypeVal
    simpa only [Function.comp_apply,sub_self,norm_zero] using
      (((hc.tendsto a).comp ha).const_sub (a : ℂ)).norm
  have hc : Tendsto (fun n => |1-c n|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hb.const_sub (1 : ℝ)).abs
  have hplane (n : ℕ) (x : Sweep.Site) : planePosition (b n) x = c n • u n x := by
    rw [planePosition_eq]
    dsimp only [c,u]
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ (hN n).ne',mul_one]
  have hdisp (n : ℕ) (x : Sweep.Site) :
      dist (v n x) (rotation (ω n).1 (u n x)) ≤ d n := by
    dsimp only [v,u,d]
    rw [position,← map_smul,LinearIsometryEquiv.dist_map,dist_eq_norm,← smul_sub,
      add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hN n).le),mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_le_two_of_mem_cell (hω n)) (inv_nonneg.mpr (hN n).le)
  refine ⟨p,e,?_,.of_forall fun n x => ?_,?_⟩
  · simpa only [zero_mul,add_zero] using (hd.add (hθ.mul_const K)).add (hc.mul_const K)
  · by_cases hx : ‖u n x‖ ≤ K
    · have hr : dist (rotation (ω n).1 (u n x)) (rotation a (u n x)) ≤ θ n * K := by
        rw [dist_comm,dist_eq_norm,rotation_apply,rotation_apply,← sub_mul,norm_mul]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      have hz : dist (z n x) (u n x) ≤ d n + θ n * K := by
        dsimp only [z]
        rw [← (rotation a).dist_map,LinearIsometryEquiv.apply_symm_apply]
        exact (dist_triangle _ (rotation (ω n).1 (u n x)) _).trans (add_le_add (hdisp n x) hr)
      have hsub : u n x - c n • u n x = (1-c n) • u n x := by rw [sub_smul,one_smul]
      have hs : dist (u n x) (planePosition (b n) x) ≤ |1-c n| * K := by
        rw [dist_eq_norm,hplane,hsub,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      simp only [p,ite_eq_left hx]
      exact (dist_triangle _ (u n x) _).trans (add_le_add hz hs)
    · simp only [p,ite_eq_right hx,dist_self]
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (hN n).le))
        (mul_nonneg (norm_nonneg _) hK.le)) (mul_nonneg (abs_nonneg _) hK.le)
  · filter_upwards [hb.eventually_const_lt (by norm_num : (1/2 : ℝ) < 1),
      hd.eventually_lt_const zero_lt_one] with n hn hdn
    intro F hF
    have hnorm {y : ℂ} (hy : y ∈ F) : ‖y‖ ≤ R := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hF hy
    have hm : Bornology.IsBounded (magnify (N n) (rotation a '' F)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨N n * R,?_⟩
      rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [norm_smul,Real.norm_of_nonneg (hN n).le,LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (hnorm hy) (hN n).le
    ext x
    change p n x ∈ F ↔ x ∈ Sweep.sites (ω n) (magnify (N n) (rotation a '' F))
    rw [mem_sites hm,mem_magnify_rotation (hN n).ne']
    change p n x ∈ F ↔ z n x ∈ F
    by_cases hx : ‖u n x‖ ≤ K
    · simp only [p,ite_eq_left hx]
    · have hu : K < ‖u n x‖ := lt_of_not_ge hx
      have hcn : (1/2 : ℝ) < c n := hn
      have hbp : R < ‖planePosition (b n) x‖ := by
        rw [hplane,norm_smul,Real.norm_of_nonneg (by linarith only [hcn])]
        have hmul := mul_lt_mul_of_pos_right hcn (hK.trans hu)
        dsimp only [K] at hu
        linarith only [hmul,hu,hR]
      have htri : ‖u n x‖ ≤ d n + ‖v n x‖ := by
        calc
          _ = dist (rotation (ω n).1 (u n x)) 0 := by
            rw [dist_zero_right,LinearIsometryEquiv.norm_map]
          _ ≤ dist (rotation (ω n).1 (u n x)) (v n x) + dist (v n x) 0 := dist_triangle ..
          _ ≤ _ := by
            rw [dist_comm (rotation (ω n).1 (u n x)),dist_zero_right]
            exact add_le_add (hdisp n x) le_rfl
      have hzp : R < ‖z n x‖ := by
        dsimp only [z]
        rw [LinearIsometryEquiv.norm_map]
        dsimp only [K] at hu
        linarith only [htri,hu,hdn,hR]
      simp only [p,ite_eq_right hx]
      exact iff_of_false (fun h => (not_le_of_gt hbp) (hnorm h)) (fun h => (not_le_of_gt hzp) (hnorm h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
