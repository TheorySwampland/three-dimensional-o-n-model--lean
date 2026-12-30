module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Cancel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Partition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The response of the maximum and the minimum of two profiles. Additions
at a positive distance do not interact, and any two additions without
common support are limits of such pairs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
namespace Slope

open Filter Finset
open scoped Topology

variable {A : C(Circle, ℝ) → ℝ} {a δ ε : ℝ} {f g : C(Circle, ℝ)}

/-- Additions at a positive distance do not interact. -/
theorem separate (h : Slope A a) (hf : 0 ≤ f) (hg : 0 ≤ g) (hδ : 0 < δ)
    (hd : ∀ z w, f z ≠ 0 → g w ≠ 0 → δ ≤ dist z w) (u : C(Circle, ℝ)) :
    A (u+f+g) + A u = A (u+f) + A (u+g) := by
  obtain ⟨G,hG₀,hG⟩ : ∃ G : ℝ, 0 ≤ G ∧ ∀ w, g w ≤ G := by
    obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn ⟨1,Set.mem_univ (1:Circle)⟩ g.continuous.continuousOn
    exact ⟨g w,hg w,fun x => hw (Set.mem_univ x)⟩
  let B := 8*G/δ^2
  have hB : 0 ≤ B := by positivity
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (60/δ)
  have hpos {n : ℕ} (hn : n₀ ≤ n) : (0:ℝ) < n :=
    (show 0 < 60/δ by positivity).trans (hn₀.trans_le (Nat.cast_le.mpr hn))
  have hstep {n : ℕ} (hn : n₀ ≤ n) : 15/(n:ℝ) ≤ δ/4 := by
    have h₁ : 60/δ < n := hn₀.trans_le (Nat.cast_le.mpr hn)
    rw [div_lt_iff₀ hδ] at h₁
    rw [div_le_iff₀ (hpos hn)]
    linarith only [h₁]
  have key {n : ℕ} (hn : n₀ ≤ n) :
      A (u+f+g) - A (u+g) ≤ A (u+f) - A u + 225*B*a/n ∧
        A (u+f) + A (u+g) ≤ A (u+f+g) + A u := by
    have hn' := hpos hn
    have hs := hstep hn
    have hs₀ : (0:ℝ) ≤ 15/n := by positivity
    obtain ⟨p,z,hp,hz,hsub,hsum⟩ := exists_pieces hf (Nat.cast_pos.mp hn')
    have hr : 14/(n:ℝ) < 15/n := div_lt_div_of_pos_right (by norm_num) hn'
    have hfar (i : ℕ) (hi : p i ≠ 0) (w : Circle) (hw : dist w (z i) < δ/2) : g w = 0 := by
      by_contra hgw
      obtain ⟨x,hx⟩ : ∃ x, p i x ≠ 0 := by
        by_contra! hx
        exact hi (ContinuousMap.ext hx)
      have hxz : dist x (z i) ≤ 14/n := not_lt.mp fun h' => hx (hz i x h')
      have h₁ := hd x w (hsub i x hx) hgw
      have h₂ := dist_triangle_right x w (z i)
      linarith only [h₁,h₂,hxz,hw,hs,hr,hδ]
    have hb (w : Circle) : g w + B*(15/n)^2 ≤ B*(δ/2)^2 := by
      have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀ hs 2) hB
      have h₂ : B*(δ/4)^2 = G/2 := by
        dsimp only [B]
        field_simp
        ring
      have h₃ : B*(δ/2)^2 = 2*G := by
        dsimp only [B]
        field_simp
        ring
      linarith only [h₁,h₂,h₃,hG w,hG₀]
    have h₁ := h.short_sum (range n) p z hr (hs.trans (by linarith only [hδ])) hs₀ hB
      (fun i _ => hp i) (fun i _ => hz i) (fun i _ => hfar i) hb u
    have h₂ := h.super_sum (range n) p z hr (fun i _ => hp i) hg (fun i _ => hz i)
      (fun i _ hi w hw => hfar i hi w (hw.trans_le (hs.trans (by linarith only [hδ])))) u
    rw [hsum] at h₁ h₂
    refine ⟨h₁.trans_eq ?_,h₂⟩
    rw [card_range]
    field_simp
    ring
  refine le_antisymm ?_ (key le_rfl).2
  have hl : Tendsto (fun n : ℕ => A (u+f) - A u + 225*B*a/n) atTop (𝓝 (A (u+f) - A u + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).const_add _
  have h' := ge_of_tendsto hl (eventually_atTop.mpr ⟨n₀,fun n hn => (key hn).1⟩)
  linarith only [h']

/-- Additions without common support do not interact. -/
theorem disjoint (h : Slope A a) (hf : 0 ≤ f) (hg : 0 ≤ g) (hd : ∀ z, f z * g z = 0)
    (u : C(Circle, ℝ)) : A (u+f+g) + A u = A (u+f) + A (u+g) := by
  have ha := h.nonneg
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨e,he,hea⟩ : ∃ e : ℝ, 0 < e ∧ 4*(e*a) ≤ ε := by
    refine ⟨ε/(4*(a+1)),by positivity,?_⟩
    rw [show 4*(ε/(4*(a+1))*a) = ε*(a/(a+1)) by field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith only))
  let cut (f : C(Circle, ℝ)) : C(Circle, ℝ) := ⟨fun x => max (f x - e) 0,by fun_prop⟩
  have hc₀ (f : C(Circle, ℝ)) : 0 ≤ cut f := fun x => le_max_right _ _
  have hc₁ {f : C(Circle, ℝ)} (hf : 0 ≤ f) (x : Circle) : cut f x ≤ f x :=
    max_le (sub_le_self _ he.le) (hf x)
  have hc₂ (f : C(Circle, ℝ)) (x : Circle) : f x ≤ cut f x + e :=
    sub_le_iff_le_add.mp (le_max_left _ _)
  have hc₃ (f : C(Circle, ℝ)) (x : Circle) (hx : cut f x ≠ 0) : e < f x := by
    by_contra! h'
    exact hx (max_eq_right (sub_nonpos.mpr h'))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) e he
  have hs := h.separate (hc₀ f) (hc₀ g) hδ (fun z w hz hw => by
    by_contra! h'
    have h₁ := hc₃ f z hz
    have h₂ := hc₃ g w hw
    have h₃ : f w = 0 := (mul_eq_zero.mp (hd w)).resolve_right (he.trans h₂).ne'
    have h₄ := hu h'
    rw [h₃, Real.dist_eq, sub_zero] at h₄
    exact absurd (h₁.trans_le (le_abs_self _)) h₄.not_gt) u
  have near {v w : C(Circle, ℝ)} {t : ℝ} (h₁ : v ≤ w) (h₂ : ∀ x, w x ≤ v x + t) :
      A v ≤ A w ∧ A w ≤ A v + t*a := ⟨h.mono h₁,h.close h₂⟩
  have n₁ := near (v := u + cut f) (w := u+f) (t := e)
    (fun x => add_le_add_right (hc₁ hf x) (u x)) fun x => by
      change u x + f x ≤ u x + cut f x + e
      linarith only [hc₂ f x]
  have n₂ := near (v := u + cut g) (w := u+g) (t := e)
    (fun x => add_le_add_right (hc₁ hg x) (u x)) fun x => by
      change u x + g x ≤ u x + cut g x + e
      linarith only [hc₂ g x]
  have n₃ := near (v := u + cut f + cut g) (w := u+f+g) (t := 2*e)
    (fun x => add_le_add (add_le_add_right (hc₁ hf x) (u x)) (hc₁ hg x)) fun x => by
      change u x + f x + g x ≤ u x + cut f x + cut g x + 2*e
      linarith only [hc₂ f x,hc₂ g x]
  have hp : 0 ≤ e*a := mul_nonneg he.le ha
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [n₁.1,n₁.2,n₂.1,n₂.2,n₃.1,n₃.2,hs,hea,hp]

theorem modular (h : Slope A a) (f g : C(Circle, ℝ)) :
    A f + A g = A (f ⊔ g) + A (f ⊓ g) := by
  have hs := h.disjoint (f := f - f ⊓ g) (g := g - f ⊓ g)
    (fun x => sub_nonneg.mpr (min_le_left (f x) (g x)))
    (fun x => sub_nonneg.mpr (min_le_right (f x) (g x))) (fun x => by
      change (f x - min (f x) (g x)) * (g x - min (f x) (g x)) = 0
      rcases le_total (f x) (g x) with h | h
      · rw [min_eq_left h, sub_self, zero_mul]
      · rw [min_eq_right h, sub_self, mul_zero]) (f ⊓ g)
  rw [show f ⊓ g + (f - f ⊓ g) + (g - f ⊓ g) = f ⊔ g from ContinuousMap.ext fun x => by
      change min (f x) (g x) + (f x - min (f x) (g x)) + (g x - min (f x) (g x)) = max (f x) (g x)
      linarith only [min_add_max (f x) (g x)],
    add_sub_cancel, add_sub_cancel] at hs
  exact hs.symm

end Slope
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
