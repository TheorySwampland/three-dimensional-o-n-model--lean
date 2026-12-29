module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Shells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Below three halves the sphere comparison is contradictory. First
take many shells, then let the aperture grow. The positive inner
excess dominates the shell and every bounded remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Filter Finset
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology Classical

variable {c : Site → ℝ} {g : ℕ → Site → ℝ} {d ζ : ℝ}

private theorem choose_count (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ a/k + b*Real.sqrt (1/k) ≤ ε := by
  have h₁ : Tendsto (fun k : ℕ => a/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₃ := (Real.continuous_sqrt.tendsto 0).comp h₂
  rw [Real.sqrt_zero] at h₃
  have h₄ := h₁.add (h₃.const_mul b)
  rw [mul_zero,add_zero] at h₄
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and (h₄.eventually (gt_mem_nhds hε))).exists
  exact ⟨k,hk,hk'.le⟩

theorem Sphere.false (h : Sphere c g d ζ) (h₁ : 1 ≤ d) (h₂ : d < 3/2) (hζ : 0 < ζ) : False := by
  obtain ⟨a,ha,b,hb,hs⟩ := h.thin h₁ h₂
  obtain ⟨k,hk,hk'⟩ := choose_count a b (show 0 < ζ/160 by positivity)
  obtain ⟨E,hE,hi⟩ := h.inner h₁ h₂ hζ (8*k)
  obtain ⟨P,hP,ho⟩ := h.outer
  have hz : ∀ᶠ M : ℕ in atTop, |∑ i ∈ box (8*M), (c i - g M i)| < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp h.balance).eventually (gt_mem_nhds one_pos)
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp (hs.and (hi.and hz))
  let F := 1+E+P*(k:ℝ)^3
  have hF : 0 ≤ F := by positivity
  have ht := (tendsto_rpow_atTop (show 0 < 3-2*d by linarith only [h₂])).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨p,hp,hp₂,hp'⟩ := ((eventually_ge_atTop M₀).and ((eventually_ge_atTop 2).and
    (ht.eventually (eventually_gt_atTop (160*F/ζ))))).exists
  obtain ⟨j,hj,hcard⟩ := pigeon hk hp₂
  let M := aperture k p j
  have hpM : 4*p ≤ M := by
    unfold M aperture
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hM : M ≤ 8*p*k := by
    unfold M aperture
    calc
      _ ≤ 4*p*(k+k) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨h₃,h₄,h₅⟩ := hM₀ M (by omega)
  let R := 2*((M:ℝ)+1)
  let w := 2*((p:ℝ)+1)
  let f := fun i => c i - g M i
  let U := (box (8*M)).filter fun i => w + radius (embed i) ≤ R
  let W := (box (8*M)).filter fun i => R + w < radius (embed i)
  let V := ((box (8*M)).filter fun i => ¬ w + radius (embed i) ≤ R).filter
    fun i => ¬ R + w < radius (embed i)
  have hw : 0 < w := by unfold w; positivity
  have hsum : ∑ i ∈ box (8*M), f i = ∑ i ∈ U, f i + (∑ i ∈ W, f i + ∑ i ∈ V, f i) := by
    have hW : W = ((box (8*M)).filter fun i => ¬ w + radius (embed i) ≤ R).filter
        fun i => R + w < radius (embed i) := by
      ext i
      simp only [W,mem_filter,not_le]
      exact ⟨fun hi => ⟨⟨hi.1,by linarith only [hi.2,hw]⟩,hi.2⟩,fun hi => ⟨hi.1.1,hi.2⟩⟩
    rw [hW,sum_filter_add_sum_filter_not,sum_filter_add_sum_filter_not]
  have hV : V ⊆ crust k p j := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
    have hi₃ := not_le.mp (mem_filter.mp hi₁).2
    have hi₄ := not_lt.mp hi₂
    refine mem_filter.mpr ⟨Critical.mem_box_norm.mpr ?_,abs_le.mpr ⟨?_,?_⟩⟩
    · refine (norm_radius i).1.trans (hi₄.trans ?_)
      unfold R w
      have h₆ : 2*(M+1)+2*(p+1) ≤ 22*p*k := by
        have : p ≤ p*k := Nat.le_mul_of_pos_right _ (by omega)
        calc
          _ ≤ 2*(8*p*k)+2*p+4 := by omega
          _ ≤ 16*(p*k)+4*p := by rw [mul_assoc 8 p k]; omega
          _ ≤ _ := by rw [mul_assoc 22 p k]; omega
      exact_mod_cast h₆
    · change -w ≤ _ - R
      linarith only [hi₃]
    change _ - R ≤ w
    linarith only [hi₄]
  have e₁ : ζ/80*(M:ℝ)^(3-2*d) - E ≤ ∑ i ∈ U, f i := by
    refine h₄ p ?_ (by omega)
    calc
      _ ≤ 8*p*k := hM
      _ = _ := by ring
  have e₂ := ho k p M (by omega) hk hM
  change |∑ i ∈ W, f i| ≤ _ at e₂
  have e₃ := (h₃ k p j hk hp₂ hj rfl hcard V hV).trans
    (mul_le_mul_of_nonneg_right hk' (Real.rpow_nonneg (Nat.cast_nonneg M) _))
  change |∑ i ∈ V, f i| ≤ _ at e₃
  change |∑ i ∈ box (8*M), f i| < 1 at h₅
  rw [hsum] at h₅
  have e₄ : (p:ℝ)^(3-2*d) ≤ (M:ℝ)^(3-2*d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast (show p ≤ M by omega))
      (by linarith only [h₂])
  rw [Function.comp_apply,div_lt_iff₀ hζ] at hp'
  have e₅ := mul_le_mul_of_nonneg_right e₄ hζ.le
  have e₆ := (abs_lt.mp h₅).2
  have e₇ := (abs_le.mp e₂).1
  have e₈ := (abs_le.mp e₃).1
  unfold F at hp'
  linarith only [hp',e₁,e₅,e₆,e₇,e₈]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
