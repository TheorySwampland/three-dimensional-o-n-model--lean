module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take the supremum over radii only after the quarter-power estimate.
A single recurrence then applies to the entire family of squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real Set

variable {F : ℝ → ℝ → ℝ → ℝ} {κ c C D q₀ B r q : ℝ}

private def levels (F : ℝ → ℝ → ℝ → ℝ) (κ q : ℝ) : Set ℝ :=
  (fun r => F r (κ*r) (q*r)) '' Ioi 0

private def peak (F : ℝ → ℝ → ℝ → ℝ) (κ q : ℝ) : ℝ := sSup (levels F κ q)

private theorem levels_nonempty : (levels F κ q).Nonempty :=
  ⟨_,1,zero_lt_one,rfl⟩

private theorem cap (hb : Quarter F κ q₀ B) (hp : 0 < q) (hl : q ≤ q₀) :
    ∀ x ∈ levels F κ q, x ≤ B*q^(1/4:ℝ) := by
  rintro _ ⟨r,hr,rfl⟩
  exact hb r q hr hp hl

private theorem entry (hb : Quarter F κ q₀ B) (hp : 0 < q) (hl : q ≤ q₀) (hr : 0 < r) :
    F r (κ*r) (q*r) ≤ peak F κ q :=
  le_csSup ⟨B*q^(1/4:ℝ),cap hb hp hl⟩ ⟨r,hr,rfl⟩

private theorem peak_step (hk : 1/8 ≤ κ) (hκ : κ < 1) (hc : 0 < c) (hu : c ≤ 1)
    (hq : 0 < q₀) (hqc : 2*q₀ ≤ c) (hB : 0 ≤ B) (ho : Ordered F)
    (he : Expansion F κ c C D q₀) (hb : Quarter F κ q₀ B)
    (q : ℝ) (hp : 0 < q) (hl : q ≤ q₀) :
    peak F κ q ≤ peak F κ (q/2) + 4*peak F κ (2/c*q^2) +
      C*(D+B*q₀^(1/4:ℝ))*q*(1+|log q|) := by
  have hkp : 0 < κ := by linarith only [hk]
  have hs : q₀ ≤ 1 := by linarith only [hqc,hu]
  have grow (u v : ℝ) (hr : 0 < u) (hv : 0 < v) (hv' : v ≤ q₀) :
      F u (u/8) (v*u) ≤ F u (κ*u) (v*u) := by
    exact ho _ _ _ _ _ hr (by positivity)
      (by rw [show u/8=1/8*u by ring]; exact mul_le_mul_of_nonneg_right hk hr.le)
      (mul_le_of_le_one_left hr.le hκ.le) (by positivity) le_rfl
      (mul_le_of_le_one_left hr.le (hv'.trans hs))
  refine csSup_le levels_nonempty ?_
  rintro _ ⟨r,(hr : 0 < r),rfl⟩
  have hf := he r (κ*r) q (B*q₀^(1/4:ℝ)) hr (by positivity) le_rfl hp hl (by positivity)
    (fun u h _ => (grow _ _ h hq le_rfl).trans (hb u q₀ h hq le_rfl))
  have h₁ := entry hb (show 0 < q/2 by positivity)
    (by linarith only [hl,hp]) (mul_pos two_pos hr)
  rw [show q/2*(2*r)=q*r by ring] at h₁
  have h₂ := ho (2*r) (κ*r) (κ*(2*r)) (q*r) (q*r) (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [hr]) hkp.le)
    (mul_le_of_le_one_left (by positivity) hκ.le) (by positivity) le_rfl
    (mul_le_mul_of_nonneg_right ((hl.trans hs).trans one_le_two) hr.le)
  have htip := (grow _ _ (mul_pos hc hr) (by positivity) (tip_ratio hc hp hl hqc)).trans
    (entry hb (by positivity) (tip_ratio hc hp hl hqc) (mul_pos hc hr))
  rw [tip_scale hc] at htip
  refine hf.trans (add_le_add (add_le_add (h₂.trans h₁)
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans htip) (by norm_num))) ?_)
  exact le_of_eq (by ring)

/-- Upgrade a uniform quarter-power estimate at any fixed width to
the estimate with one logarithmic loss. -/
theorem sharpen (hk : 1/8 ≤ κ) (hκ : κ < 1) (hc : 0 < c) (hu : c ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 < q₀) (hqc : 2*q₀ ≤ c) (hB : 0 ≤ B) :
    ∃ t K : ℝ, 0 < t ∧ 0 ≤ K ∧ ∀ F : ℝ → ℝ → ℝ → ℝ, Ordered F →
      Expansion F κ c C D q₀ → Quarter F κ q₀ B → Sharp F κ t K := by
  obtain ⟨η,K,hη,hK,hi⟩ := improve hq (show 0 < 2/c by positivity)
    (show 0 ≤ C*(D+B*q₀^(1/4:ℝ)) by positivity) hB
  refine ⟨min η q₀,K,lt_min hη hq,hK,fun F ho he hb r q hr hp hl => ?_⟩
  refine (entry hb hp (hl.trans (min_le_right _ _)) hr).trans ?_
  exact hi (peak F κ) (fun _ hv hv' => csSup_le levels_nonempty (cap hb hv hv'))
    (peak_step hk hκ hc hu hq hqc hB ho he hb) q hp (hl.trans (min_le_left _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
