module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Double

/-! The mass of one arm is finite for overlapping windows. The base window is added to the leg window, and the arm is a path between two windows with one mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk walk_nonneg weigh_nonneg arm spot nu Below run_below run_measurable nu_arm capped_arm spot_nonneg
  measurable_spent arm_lag spent)
open Marks (powerTime dose dose_cont dose_nonneg)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ a b : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ}

section Graph
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {g : Graph I E} {c d ψ : I → ℝ}

/-- One mark between two windows costs at most the time in the window of the mark. -/
theorem side_spend (hc : 0 ≤ c) (hd : 0 ≤ d) (hψ : 0 ≤ ψ) :
    (weigh c fun x => weigh ψ fun y => weigh d fun e => walk g [(x,y),(y,e)]) ≤ powerTime g (c+d) ψ 1 1 := by
  have h := run_below g
  have hm : Measurable (Z g) := measurable_Z g
  have e (x : I) : nu g (act (arm g (spot x) ψ d) (Z g)) = weigh ψ fun y => weigh d fun e => walk g [(x,y),(y,e)] :=
    nu_arm hψ hd ENNReal.one_ne_top (h []) (run_measurable g []) x
  simp only [← e,powerTime,pow_one]
  refine weigh_ensemble hc (add_nonneg hc hd) (fun x => ?_) (dose_cont _ _) (fun ρ _ hρ => dose_nonneg hψ hρ)
    (G := fun ρ => spent ψ 1 ρ*Z g ρ) (fun ρ _ hρ => ?_) ?_
  · obtain ⟨u,hu,hU⟩ := capped_arm g (ψ := ψ) (spot_nonneg x) hd
    exact ⟨_,ENNReal.mul_ne_top ENNReal.one_ne_top hu,hU.act (h [])⟩
  · rw [spent_real hψ hρ,mul_comm]
  · rw [show ∑ x, ENNReal.ofReal (c x)*act (arm g (spot x) ψ d) (Z g) 1 = _ from Site.arm_start g ψ d c hm 1,arm_lag _ _ _ _ hm]
    exact tsum_le_tsum fun u => mul_le_mul_left (Mirror.mix_mono g (le_add_of_nonneg_right hd)
      (le_add_of_nonneg_left hc) u) _
end Graph

/-- Paths from π to b with a mark in φ. -/
def sideSum (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (π φ b : Point 2 → ℝ) : ℝ :=
  weigh (inside Λ (leg ν n π)) fun x => weigh (inside Λ (mark ν n φ)) fun y => weigh (inside Λ (leg ν n b)) fun c =>
    walk (freeGraph betaChi_pos.le Λ) [(x,y),(y,c)]

/-- The kernel of an arm. -/
def sideKernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Point 2 → ℝ) (Λ : Finset Site) (n : ℕ) (x y : ↥Λ) : ℝ :=
  1/(legUnit ν n*markUnit ν n)*weigh (inside Λ (leg ν n b)) fun c => walk (freeGraph betaChi_pos.le Λ) [(x,y),(y,c)]

theorem side_kernel_eq (Λ : Finset Site) (n : ℕ) : sideSum Λ ν n π φ b = kernelSum Λ n (sideKernel ν b Λ n) π φ := by
  rw [sideSum,kernelSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [weigh,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change π (point n x.val)/legUnit ν n*(φ (point n y.val)/markUnit ν n*_) = _
  rw [sideKernel]
  ring

variable (W : World ν η U v)
include W

theorem side_limits (hπ : Spread r π) (hφ : Spread r φ) (hf : Far δ π φ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) :
    (Integrable fun X => π X*((∫ y, φ y*gaze ν U v (fun _ : Unit => b) armLabels ![X,y])/2)) ∧
    ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) → Tendsto (fun i => sideSum (Λ i) ν (v i) π φ b) U
      (𝓝 (∫ X, π X*((∫ y, φ y*gaze ν U v (fun _ : Unit => b) armLabels ![X,y])/2))) := by
  by_cases h₀ : π = 0
  · refine ⟨by simp [h₀],fun _ => ∅,fun Λ _ => ?_⟩
    have hz (i : ι) : sideSum (Λ i) ν (v i) π φ b = 0 := Finset.sum_eq_zero fun x _ => by
      change π (point (v i) x.val)/_*_ = 0
      rw [h₀,Pi.zero_apply,zero_div,zero_mul]
    refine Tendsto.congr (fun i => (hz i).symm) ?_
    simp only [h₀,Pi.zero_apply,zero_mul,integral_zero]
    exact tendsto_const_nhds
  have C := cast hπ h₀ hφ hφ hb hb hf hf hr hδ
  have hc (X : Point 2) (hX : X ∈ closure (Function.support π)) : ContinuousAt (fun X =>
      (∫ y, φ y*gaze ν U v (fun _ : Unit => b) armLabels ![X,y])/2) X :=
    (continuousAt_seq fun Y hY => (arm_mass W hb (C.mark_closed hX 0) hr hδ ((C.closed hX).trans_lt hr)).2 Y hY).div_const 2
  refine ⟨C.integrable hc,?_⟩
  obtain ⟨Λ₀,hΛ⟩ := furnish W C
  refine ⟨Λ₀,fun Λ h => ?_⟩
  obtain ⟨H⟩ := hΛ Λ h
  rw [← H.push,tendsto_map'_iff]
  refine (H.sweep C W.joint.grows (f := fun i x => (H.stage i).armMass x ((H.stage i).mark 0) ((H.stage i).leg 0)) hc
    (fun X hX => div_nonneg (arm_mass_nonneg W hb (C.mark_closed hX 0) hr hδ ((C.closed hX).trans_lt hr)) zero_le_two)
      fun y X _ hs => H.arm y X hs 0 0).congr fun i => ?_
  rw [Function.comp_apply,sideSum,weigh,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  change π (point (v i) x.val)*((Real.sqrt (axial ν (2^(v i))))⁻¹*_)/_ = π (point (v i) x.val)/legUnit ν (v i)*_
  rw [legUnit]
  have h₁ := (Real.sqrt_pos.mpr (Threshold.axial_pos W.joint.free (2^(v i)))).ne'
  field_simp
  rfl

omit W in
theorem double_mass {G : Point 2 → ℝ} (hπ : 0 ≤ π) (hm : ∀ X, π X ≠ 0 → mass φ (H X) = ENNReal.ofReal (G X))
    (hn : ∀ X, π X ≠ 0 → 0 ≤ G X) (hi : Integrable fun X => π X*G X) :
    double π φ H = ENNReal.ofReal (∫ X, π X*G X) ∧ 0 ≤ ∫ X, π X*G X := by
  have h (X : Point 2) : 0 ≤ π X*G X := by
    by_cases hX : π X = 0
    · simp [hX]
    · exact mul_nonneg (hπ X) (hn X hX)
  refine ⟨?_,integral_nonneg h⟩
  rw [double,ofReal_integral_eq_lintegral_ofReal hi (.of_forall h)]
  refine lintegral_congr fun X => ?_
  by_cases hX : π X = 0
  · simp [hX]
  · rw [hm X hX,ENNReal.ofReal_mul (hπ X)]

/-- The mass of an arm is finite for overlapping windows. -/
theorem side_finite (hπ : Spread r π) (hφ : Spread r φ) (hb : Leg t b) (hr : r < t) :
    double π φ ((limitField ν U v t).w b) ≠ ⊤ := by
  have hν := W.joint.free
  obtain ⟨M,L,hB⟩ := hb.bump
  obtain ⟨M',L',hB'⟩ := hπ.bump
  have hs : ∃ (M : ℝ) (L : ℕ), Bump (π+b) M L :=
    ⟨M'+M,max L' L,(hB'.enlarge le_rfl (le_max_left ..)).add (hB.enlarge le_rfl (le_max_right ..))⟩
  obtain ⟨C,_,h₁⟩ := time_bound W hs hφ.bump 1
  have hl (Λ : Finset Site) (n : ℕ) : 0 ≤ inside Λ (leg ν n b) := fun c => leg_nonneg hν hB c.val
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (double_bound W.joint.grows (r := r) (field_w_measurable W hb) (sideKernel ν b)
    (fun Λ n x y => mul_nonneg (by
      have h₁ := markUnit_pos hν n
      have h₂ := legUnit_pos hν n
      positivity) (weigh_nonneg (hl Λ n) fun c => walk_nonneg ..))
    (I := fun π φ => ∫ X, π X*((∫ y, φ y*gaze ν U v (fun _ : Unit => b) armLabels ![X,y])/2))
    (fun π φ δ hπ hφ hf hδ => ?_) hπ hφ (C := C) ?_)
  · obtain ⟨hi,Λ₀,h⟩ := side_limits W hπ hφ hf hb hr hδ
    have hd := double_mass (φ := φ) (H := (limitField ν U v t).w b) hπ.nonneg (fun X hX => (arm_mass W hb (hφ.around hf hX) hr hδ
      ((hπ.inside X hX).trans_lt hr)).1) (fun X hX => div_nonneg (arm_mass_nonneg W hb (hφ.around hf hX) hr hδ
        ((hπ.inside X hX).trans_lt hr)) zero_le_two) hi
    exact ⟨hd.1,hd.2,Λ₀,fun Λ hΛ => (h Λ hΛ).congr fun i => side_kernel_eq (Λ i) (v i)⟩
  · filter_upwards [h₁] with i h₁
    filter_upwards [h₁] with Λ h₁
    rw [← side_kernel_eq]
    refine le_trans ((side_spend (fun x => div_nonneg (hπ.nonneg _) (legUnit_pos hν (v i)).le) (hl Λ (v i))
      fun x => div_nonneg (hφ.nonneg _) (markUnit_pos hν (v i)).le).trans_eq ?_) h₁
    have e : inside Λ (leg ν (v i) π)+inside Λ (leg ν (v i) b) = inside Λ (leg ν (v i) (π+b)) := funext fun x =>
      (add_div (π (point (v i) x.val)) (b (point (v i) x.val)) (legUnit ν (v i))).symm
    exact congrArg (fun c => powerTime _ c _ 1 1) e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
