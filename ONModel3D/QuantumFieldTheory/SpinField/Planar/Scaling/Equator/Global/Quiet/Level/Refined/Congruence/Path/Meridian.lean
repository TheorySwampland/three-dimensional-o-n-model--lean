module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rotate the first normal onto the zero longitude and move it to the
pole in equal small steps. The second normal stays inside the safe region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path

open Metric Set Real
open Refined.Latitude (belt widths)
open scoped ComplexConjugate


open Aim (mark)
variable {α θ d φ : ℝ} {q : Aim}

theorem meridian (α d : ℝ) : tilt α (mark d 0) = mark (α+d) 0 := by
  apply equal
  · simp [tilt,mark,cos_add]
  simp [tilt,mark,sin_add,mul_comm]

theorem mark_strong (hd : -(1/50) ≤ cos d) : (mark d φ).Safe := by
  change -(1/16:ℝ) ≤ cos d
  linarith

theorem steps (hα : 0 ≤ α) (hs : α ≤ 1/100000) (n : ℕ)
    (hd : n*α ≤ π) (hc : -(1/50) ≤ cos (n*α))
    (hl : gap (mark (n*α) 0) q ≤ (1/50)^2) :
    ∃ z : Aim, z.Safe ∧ Chain (mark (n*α) 0) q pole z ∧
      gap pole z = gap (mark (n*α) 0) q := by
  induction n generalizing q with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hc hl ⊢
    exact ⟨q,safe (p := mark 0 0) hc hl,Chain.refl ..,rfl⟩
  | succ n ih =>
    have he : tilt (-α) (mark ((n+1:ℕ)*α) 0) = mark (n*α) 0 := by
      rw [meridian,Nat.cast_add,Nat.cast_one,show -α+(n+1:ℝ)*α = n*α by ring]
    have hgap := tilt_gap (-α) (mark ((n+1:ℕ)*α) 0) q
    rw [he] at hgap
    have hle : n*α ≤ ((n+1:ℕ):ℝ)*α := by push_cast; linarith
    have hc' := hc.trans (cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg (Nat.cast_nonneg _) hα) hd hle)
    have hl' := hgap.trans_le hl
    have hm := Chain.move (Step.tip (α := -α) (by rw [abs_neg,abs_of_nonneg hα]; exact hs))
      (mark_strong (φ := 0) hc) (safe hc hl) (by rw [he]; exact mark_strong hc')
      (safe hc' hl')
    rw [he] at hm
    obtain ⟨z,hz,hz',hg⟩ := ih (hle.trans hd) hc' hl'
    exact ⟨z,hz,hm.trans hz',hg.trans hgap⟩

theorem angle_bounds (ht : θ ∈ belt) (hd : d ∈ insert θ (Icc 0 (1/100))) :
    0 ≤ d ∧ d ≤ π ∧ -(1/50) ≤ cos d := by
  rcases mem_insert_iff.mp hd with rfl|h
  · exact ⟨by linarith only [ht.1,pi_gt_three],by linarith only [ht.2,pi_gt_three],
      Latitude.cos_lower ht⟩
  exact ⟨h.1,by linarith only [h.2,pi_gt_three],
    by linarith only [one_sub_sq_div_two_le_cos (x := d),pow_le_pow_left₀ h.1 h.2 2]⟩

theorem align (ht : θ ∈ belt) (hd : d ∈ insert θ (Icc 0 (1/100)))
    (hl : gap (mark d φ) q ≤ (1/50)^2) :
    ∃ z : Aim, z.Safe ∧ Chain (mark d φ) q pole z ∧ gap pole z = gap (mark d φ) q := by
  obtain ⟨h₀,hπ,hc⟩ := angle_bounds ht hd
  obtain ⟨u,hu⟩ := longitude (p := mark d φ) (q := mark d 0) rfl
  have hg := spin_gap u (mark d φ) q
  rw [hu] at hg
  have hm := Chain.move (Step.turn u) (mark_strong (φ := φ) hc) (safe hc hl)
    (by rw [hu]; exact mark_strong hc) (safe hc (hg.trans_le hl))
  rw [hu] at hm
  let n : ℕ := 400000
  let a := d/400000
  have ha : a ≤ 1/100000 := by dsimp [a]; linarith only [hπ,pi_lt_four]
  have hna : (n : ℝ)*a = d := by norm_num [n,a]; ring
  obtain ⟨z,hz,hz',hv⟩ := steps (α := a) (div_nonneg h₀ (by norm_num)) ha n
    (by rwa [hna]) (by rwa [hna]) (q := spin u q) (by rw [hna]; exact hg.trans_le hl)
  rw [hna] at hz' hv
  exact ⟨z,hz,hm.trans hz',hv.trans hg⟩

theorem connect {d' φ' : ℝ} {q' : Aim}
    (ht : θ ∈ belt) (hd : d ∈ insert θ (Icc 0 (1/100)))
    (hd' : d' ∈ insert θ (Icc 0 (1/100)))
    (he : gap (mark d φ) q = gap (mark d' φ') q')
    (hl : gap (mark d φ) q ≤ (1/50)^2) :
    Chain (mark d φ) q (mark d' φ') q' := by
  obtain ⟨p,hp,hp',hv⟩ := align ht hd hl
  obtain ⟨y,hy,hy',hw⟩ := align ht hd' (he.symm.trans_le hl)
  exact (hp'.trans (along_pole hp hy (hv.trans (he.trans hw.symm)))).trans hy'.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path
end
