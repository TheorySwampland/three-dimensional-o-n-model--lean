module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Hole

/-! The norm of a reading on a box is bounded by its norm on bounded
tests of a larger box and a small part of the full norm there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Critical Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Detect.Displacement.Posterior (Costs)

variable {β : ℝ} {S r s : ℕ} {l : Observable → ℝ} {N M n δ : ℝ} {X Y : Observable} {c : ℝ}

private def cap (c x : ℝ) : ℝ := max (-c) (min c x)

private theorem cap_continuous (c : ℝ) : Continuous (cap c) := by
  unfold cap
  fun_prop

private theorem cap_abs (hc : 0 ≤ c) (x : ℝ) : |cap c x| ≤ c :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem cap_rest (hc : 0 < c) (x : ℝ) : |x - cap c x| ≤ |x| * min 1 (|x|/c) := by
  by_cases h : |x| ≤ c
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [cap,min_eq_right h₂,max_eq_right h₁,sub_self,abs_zero]
    positivity
  have h' := not_le.mp h
  rw [min_eq_left ((one_le_div hc).mpr h'.le),mul_one]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h' ⊢
    rw [cap,min_eq_left h'.le,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
    linarith
  rw [abs_of_nonpos hx] at h' ⊢
  rw [cap,min_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonpos (by linarith)]
  linarith

/-- The first moment with a wall weight sees only the inner prediction
and the mean of the weight for the law with a hole. -/
private theorem weighted {b : ℕ} {C A : ℝ} [Coupling β] (hc : Costs β b C A) (hr : b ≤ r)
    (hs : 8*r < s) (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    {m : Observable} (hm : Continuous m) (hmd : DependsOn m (cubeWall s : Set Site))
    (hm₀ : ∀ σ, 0 ≤ m σ) :
    (∫ σ, |gibbsAverage β (box (s-1)) X σ| * m σ ∂(freeCube β s).toMeasure) ≤
      C * A * prediction β X r * ∫ σ, m σ ∂(Detect.outside β r s).toMeasure := by
  have hr₀ : 0 < r := by have := hc.lower; omega
  have hs₀ : 0 < s := by omega
  let Z := gibbsAverage β (box (r-1)) X
  have hZ : Continuous Z := continuous_update _ hX
  have hZd : DependsOn Z (box r : Set Site) :=
    (Detect.wall_dependsOn hr₀ hX.measurable hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hb := IsBoundedObservable.of_continuous hZ
  have he : gibbsAverage β (box (s-1)) X = gibbsAverage β (box (s-1)) Z :=
    (Detect.gibbsAverage_tower (Cut.box_subset (by omega)) (.of_continuous hX)).symm
  have hfix : ∀ σ η, m (fillRegion (box (s-1)) σ η) = m σ := fun σ η =>
    hmd fun x hx => dite_eq_right (Finset.mem_sdiff.mp hx).2
  have ho := hc.outer_bound hr hs ⟨hb,hZd⟩
    (H := m) ⟨.of_continuous hm,hmd,hm₀⟩
  simp only [abs_of_nonneg (hm₀ _)] at ho
  refine le_trans ?_ ho
  have hza : Continuous fun σ => |Z σ| := hZ.abs
  have hi (F : Observable) (hF : Continuous F) :
      Integrable F (freeCube β s).toMeasure := (IsBoundedObservable.of_continuous hF).integrable _
  calc
    _ ≤ ∫ σ, gibbsAverage β (box (s-1)) (fun τ => |Z τ|) σ * m σ ∂(freeCube β s).toMeasure := by
      refine integral_mono (hi _ ((continuous_update _ hX).abs.mul hm))
        (hi _ ((continuous_update _ hza).mul hm)) fun σ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hm₀ σ)
      rw [he]
      exact abs_integral_le_integral_abs
    _ = ∫ σ, |Z σ| * m σ ∂(freeCube β s).toMeasure := by
      have hh (σ) : gibbsAverage β (box (s-1)) (fun τ => |Z τ|) σ * m σ =
          gibbsAverage β (box (s-1)) (fun τ => |Z τ| * m τ) σ := by
        rw [Detect.gibbsAverage_finite hza.measurable,Detect.gibbsAverage_finite
          (show Measurable fun τ => |Z τ| * m τ from (hza.mul hm).measurable)]
        simp only [← integral_patternLaw,hfix,integral_mul_const]
      simp only [hh]
      exact wall_integral hs₀ (hi _ (hza.mul hm))

theorem norm_bound {η : ℝ} (hη : 0 < η) : ∃ b K : ℕ, ∃ M : ℝ, 2 ≤ b ∧ 16 ≤ K ∧ 0 < M ∧
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν → ∀ (S : ℕ) (l : Observable → ℝ), Reader β S l →
      ∀ (r : ℕ) (n N : ℝ), b ≤ r → K*r ≤ S → 0 ≤ N → Tested l (K*r) n → Bounded β l (K*r) N →
        Bounded β l r (M*n + η*N) := by
  obtain ⟨b,C,A,hc⟩ := Detect.Displacement.Posterior.costs Current.bounded_twist
  obtain ⟨D,hD,hn⟩ := Detect.nested Current.bounded_twist
  have hcb := hc betaChi ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hB : 0 < C*A := mul_pos hcb.pos hcb.exterior_pos
  obtain ⟨K,hK,ho⟩ := outside_small (δ := η/(2*(C*A))) (by positivity)
  let M := 2*(C*A)*D/η
  have hM : 0 < M := by positivity
  refine ⟨b,K,M,hcb.lower,hK,hM,?_⟩
  intro β ν hν S l hl r n N hr hS hN ht hb X hX hd
  have hr₀ : 1 ≤ r := by have := hcb.lower; omega
  let s := K*r
  have hs : 8*r < s := by unfold s; nlinarith
  have hs₀ : 0 < s := by omega
  let p := Detect.prediction β X r
  have hp : 0 ≤ p := prediction_nonneg X r
  let Y := gibbsAverage β (box (s-1)) X
  have hY : Continuous Y := continuous_update _ hX
  have hYd : DependsOn Y (cubeWall s : Set Site) :=
    Detect.wall_dependsOn hs₀ hX.measurable (hd.mono (Finset.coe_subset.mpr
      (Cut.box_subset (by omega))))
  have hYb : DependsOn Y (box s : Set Site) :=
    hYd.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hl' : l X = l Y := (hl.wall (by omega) hX).symm
  have hps : prediction β X s ≤ D*p := hn β ν hν hr₀ (by omega) hX hd
  have hpY : prediction β Y s = prediction β X s := by
    unfold Detect.prediction
    rw [Detect.gibbsAverage_tower (Finset.Subset.refl _) (.of_continuous hX)]
  rw [hl']
  rcases hp.eq_or_lt with hp₀ | hp₀
  · have hz := hb Y hY hYb
    rw [hpY] at hz
    have hh : prediction β X s ≤ 0 := by rwa [← hp₀,mul_zero] at hps
    refine hz.trans ((mul_nonpos_of_nonneg_of_nonpos hN hh).trans ?_)
    change 0 ≤ _ * p
    rw [← hp₀,mul_zero]
  let c := M*p
  have hc₀ : 0 < c := mul_pos hM hp₀
  let T : Observable := fun σ => cap c (Y σ)
  let m : Observable := fun σ => min 1 (|Y σ|/c)
  have hT : Continuous T := (cap_continuous c).comp hY
  have hm : Continuous m := continuous_const.min (hY.abs.div_const c)
  have hTd : DependsOn T (box s : Set Site) := fun σ τ h => congrArg (cap c) (hYb h)
  have h₁ : |l T| ≤ c*n := by
    have hq := ht (c⁻¹ • T) (hT.const_smul _)
      (fun σ τ h => congrArg (c⁻¹ • ·) (hTd h)) fun σ => by
        rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hc₀),
          inv_mul_le_iff₀ hc₀,mul_one]
        exact cap_abs hc₀.le _
    rw [hl.smul _ _ hT,abs_mul,abs_of_pos (inv_pos.mpr hc₀),inv_mul_le_iff₀ hc₀] at hq
    exact hq
  have hi (F : Observable) (hF : Continuous F) :
      Integrable F (freeCube β s).toMeasure := (IsBoundedObservable.of_continuous hF).integrable _
  have hm₀ (σ) : m σ ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold m; positivity,min_le_left _ _⟩
  have h₂ : |l (Y - T)| ≤ N*(η*p) := by
    refine (hb _ (hY.sub hT) (fun σ τ h => congrArg₂ (· - ·) (hYb h) (hTd h))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hN
    refine (Detect.prediction_le_integral hs₀ (hY.sub hT).measurable (hi _ (hY.sub hT))).trans ?_
    refine (integral_mono (hi _ (hY.sub hT).abs) (hi _ (hY.abs.mul hm))
      fun σ => cap_rest hc₀ (Y σ)).trans ?_
    refine (weighted (hc β inferInstance) hr hs hX hd hm
      (fun σ τ h => congrArg (fun x => min 1 (|x|/c)) (hYd h)) fun σ => (hm₀ σ).1).trans ?_
    have hw := ho β inferInstance r hr₀ m hm (fun σ τ h => congrArg (fun x => min 1 (|x|/c)) (hYd h)) hm₀
    have hu : (∫ σ, m σ ∂(freeCube β s).toMeasure) ≤ D/M := by
      have hq := integral_mono (hi _ hm) ((hi _ hY.abs).div_const c)
        fun σ => min_le_right 1 (|Y σ|/c)
      rw [integral_div] at hq
      refine hq.trans ?_
      change Detect.prediction β X s / c ≤ _
      rw [div_le_div_iff₀ hc₀ hM]
      nlinarith only [mul_le_mul_of_nonneg_right hps hM.le]
    have hv : D/M = η/(2*(C*A)) := by unfold M; field_simp
    calc
      _ ≤ C*A*p*(η/(2*(C*A))+η/(2*(C*A))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith only [hw,hu,hv]
      _ = η*p := by
        have h₃ := hcb.pos.ne'
        have h₄ := hcb.exterior_pos.ne'
        field_simp
        ring
  calc
    |l Y| = |l T + l (Y - T)| := by rw [hl.sub hY hT]; congr 1; ring
    _ ≤ c*n + N*(η*p) := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = (M*n+η*N)*p := by unfold c; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
