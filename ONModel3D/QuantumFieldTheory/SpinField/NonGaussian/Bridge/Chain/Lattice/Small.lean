module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.First

/-! A mark away from the legs is absolutely continuous in the volume. Its first time moment is linear in the mean of its profile over the lattice cells, and every higher moment is at most the square root of that mean. The constants depend only on a dominating profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic.Limit (Joint)
open Harmonic.Spatial (point point_dist)
open Marks (powerTime)
open Qualification (amplitude amplitude_pos)
open Critical (mem_box_norm)
open scoped Topology
variable {ι : Type} {f : Filter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {η t M M' : ℝ} {n L : ℕ} {A Ψ ψ : Point 2 → ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

/-- The mean of a profile over the lattice cells inside a box. -/
def filling (Λ : Finset Site) (n : ℕ) (ψ : Point 2 → ℝ) : ℝ :=
  (∑ x : ↥Λ, ψ (point n x.val)) / ((2:ℝ)^n)^3

theorem filling_nonneg (h : 0 ≤ ψ) : 0 ≤ filling Λ n ψ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => h _) (by positivity)

theorem Bump.lattice (h : Bump A M L) {x : Site} (hx : A (point n x) ≠ 0) : x ∈ box (L*2^n) := by
  have hs := h.support _ hx
  rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at hs
  exact mem_box_norm.mpr (hs.trans_eq (by push_cast; rfl))

/-- The first time moment of a mark is linear in its mean. -/
theorem small_first_on {P : ℕ → Prop} (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (hA : Bump A M L) (hΨ : Bump Ψ M' L) (ht : 0 < t)
    (hs : ∀ X Y, A X ≠ 0 → Ψ Y ≠ 0 → t ≤ dist X Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f, ∀ Λ : Finset Site, ∀ ψ : Point 2 → ℝ, 0 ≤ ψ → ψ ≤ Ψ →
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν (v i) A)) (inside Λ (mark ν (v i) ψ)) 1 1 ≤
        C * filling Λ (v i) ψ := by
  have hν := h.free
  obtain ⟨K,hK,hb⟩ := vertex_bound_on h hw hv hη hη' ht L
  have hM := hA.scale_nonneg
  refine ⟨K*(M*(2*(L:ℝ)+1)^3)^2,by positivity,?_⟩
  filter_upwards [hb] with i hi Λ ψ hψ hle
  have hp : (0:ℝ) < 2^(v i) := by positivity
  have hx := Threshold.axial_pos hν (2^(v i))
  have hB := amplitude_pos hν (2^(v i))
  have hU := legUnit_pos hν (v i)
  have hU' := markUnit_pos hν (v i)
  let w := inside Λ (leg ν (v i) A)
  have hw : 0 ≤ w := fun x => leg_nonneg hν hA x.val
  let G := axial ν (2^(v i))*amplitude ν (2^(v i))
  have hG : 0 < G := mul_pos hx hB
  let S := ∑ a, w a
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => hw a
  have hS' : S ≤ M*(2*(L:ℝ)+1)^3*((2:ℝ)^(v i))^3/legUnit ν (v i) := weight_sum hA hU
  have far {a y : ↥Λ} (ha : w a ≠ 0) (hy : ψ (point (v i) y.val) ≠ 0) :
      a.val ∈ box (L*2^(v i)) ∧ y.val ∈ box (L*2^(v i)) ∧ t*(2:ℝ)^(v i) ≤ dist a.val y.val := by
    have h₁ : A (point (v i) a.val) ≠ 0 := fun h0 => ha (by
      change A (point (v i) a.val)/_ = 0
      rw [h0,zero_div])
    have h₂ : Ψ (point (v i) y.val) ≠ 0 := fun h0 => hy (le_antisymm ((hle _).trans_eq h0) (hψ _))
    refine ⟨hA.lattice h₁,hΨ.lattice h₂,?_⟩
    have hd := hs _ _ h₁ h₂
    rwa [point_dist,le_div_iff₀ hp] at hd
  have hrow (y : ↥Λ) (hy : ψ (point (v i) y.val) ≠ 0) :
      ∑ a, ∑ b, w a * w b * pairResponse (freeGraph betaChi_pos.le Λ) 1 a b y ≤ S^2*(K*G) := by
    rw [sq,Finset.sum_mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases ha : w a = 0
    · rw [ha,zero_mul,zero_mul,zero_mul]
    by_cases hb : w b = 0
    · rw [hb,mul_zero,zero_mul,zero_mul]
    obtain ⟨a₁,y₁,d₁⟩ := far ha hy
    obtain ⟨b₁,_,d₂⟩ := far hb hy
    exact mul_le_mul_of_nonneg_left ((vertex_box hν a b y).trans (hi _ a₁ _ b₁ _ y₁ d₁ d₂))
      (mul_nonneg (hw a) (hw b))
  rw [time_first hw]
  have hunit : (M*(2*(L:ℝ)+1)^3*((2:ℝ)^(v i))^3/legUnit ν (v i))^2*(K*G)/markUnit ν (v i) =
      K*(M*(2*(L:ℝ)+1)^3)^2/((2:ℝ)^(v i))^3 := by
    rw [div_pow,legUnit_sq hν,markUnit]
    unfold G
    field_simp
  calc _ ≤ ∑ y : ↥Λ, ψ (point (v i) y.val)/markUnit ν (v i)*
        ((M*(2*(L:ℝ)+1)^3*((2:ℝ)^(v i))^3/legUnit ν (v i))^2*(K*G)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        change ψ (point (v i) y.val)/markUnit ν (v i)*_ ≤ _
        by_cases hy : ψ (point (v i) y.val) = 0
        · rw [hy,zero_div,zero_mul,zero_mul]
        have hn : 0 ≤ ∑ a, ∑ b, w a * w b * pairResponse (freeGraph betaChi_pos.le Λ) 1 a b y :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hw a) (hw b))
            (pairResponse_nonneg _ (by exact zero_le_one) a b y)
        refine mul_le_mul_of_nonneg_left ((half_le_self hn).trans ((hrow y hy).trans ?_)) (div_nonneg (hψ _) hU'.le)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS hS' 2) (by positivity)
    _ = K*(M*(2*(L:ℝ)+1)^3)^2 * filling Λ (v i) ψ := by
        rw [filling,← Finset.sum_mul,← Finset.sum_div,div_mul_eq_mul_div,mul_div_assoc,hunit]
        ring

theorem small_first (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (hA : Bump A M L) (hΨ : Bump Ψ M' L) (ht : 0 < t)
    (hs : ∀ X Y, A X ≠ 0 → Ψ Y ≠ 0 → t ≤ dist X Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f, ∀ Λ : Finset Site, ∀ ψ : Point 2 → ℝ, 0 ≤ ψ → ψ ≤ Ψ →
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν (v i) A)) (inside Λ (mark ν (v i) ψ)) 1 1 ≤
        C * filling Λ (v i) ψ :=
  small_first_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' hA hΨ ht hs

/-- Every positive time moment is small together with the mean of the mark. -/
theorem small_time_on {P : ℕ → Prop} (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (hA : Bump A M L) (hΨ : Bump Ψ M' L) (ht : 0 < t)
    (hs : ∀ X Y, A X ≠ 0 → Ψ Y ≠ 0 → t ≤ dist X Y) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f, ∀ᶠ Λ in atTop, ∀ ψ : Point 2 → ℝ, 0 ≤ ψ → ψ ≤ Ψ →
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν (v i) A)) (inside Λ (mark ν (v i) ψ)) 1 (m+1) ≤
        C * Real.sqrt (filling Λ (v i) ψ) := by
  have hν := h.free
  obtain ⟨C₁,hC₁,h₁⟩ := small_first_on h hw hv hη hη' hA hΨ ht hs
  obtain ⟨C₂,hC₂,h₂⟩ := mark_time_on hν hw hη hη' hA hΨ (2*m+1)
  refine ⟨2*(C₁+C₂),by positivity,?_⟩
  filter_upwards [h₁,h.grows.eventually h₂,hv] with i e₁ e₂ hsel
  filter_upwards [e₂ hsel] with Λ e₃ ψ hψ hle
  have hw : 0 ≤ inside Λ (leg ν (v i) A) := fun x => leg_nonneg hν hA x.val
  have hU := markUnit_pos hν (v i)
  have hV : 0 ≤ inside Λ (mark ν (v i) ψ) := fun x => div_nonneg (hψ _) hU.le
  have hV' : inside Λ (mark ν (v i) ψ) ≤ inside Λ (mark ν (v i) Ψ) := fun x =>
    div_le_div_of_nonneg_right (hle _) hU.le
  have hρ := filling_nonneg (Λ := Λ) (n := v i) hψ
  refine optimize (by positivity) hρ fun c hc => ?_
  have h₃ := time_interpolate (freeGraph betaChi_pos.le Λ) hw hV m hc
  have h₄ := mul_le_mul_of_nonneg_left (e₁ Λ ψ hψ hle) hc.le
  have h₅ := mul_le_mul_of_nonneg_left ((time_mono (freeGraph betaChi_pos.le Λ) hw hV hV' (2*m+1)).trans e₃)
    (inv_pos.mpr hc).le
  have h₆ : 0 ≤ C₂*(c*filling Λ (v i) ψ) := by positivity
  have h₇ : 0 ≤ C₁*c⁻¹ := by positivity
  have h₈ : 0 ≤ C₁*(c*filling Λ (v i) ψ) := by positivity
  have h₉ : 0 ≤ C₂*c⁻¹ := by positivity
  linarith only [h₃,h₄,h₅,h₆,h₇,h₈,h₉]

theorem small_time (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (hA : Bump A M L) (hΨ : Bump Ψ M' L) (ht : 0 < t)
    (hs : ∀ X Y, A X ≠ 0 → Ψ Y ≠ 0 → t ≤ dist X Y) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f, ∀ᶠ Λ in atTop, ∀ ψ : Point 2 → ℝ, 0 ≤ ψ → ψ ≤ Ψ →
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν (v i) A)) (inside Λ (mark ν (v i) ψ)) 1 (m+1) ≤
        C * Real.sqrt (filling Λ (v i) ψ) :=
  small_time_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' hA hΨ ht hs m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
