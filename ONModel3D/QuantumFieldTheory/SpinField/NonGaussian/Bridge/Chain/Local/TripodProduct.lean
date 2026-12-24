module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodShift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Compare

/-! The product form of two legs at one double for arbitrary windows, at the origin and at moving sites, with uniform convergence on every ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel kernel_nonneg)
open Harmonic.Pair (profile)
open Harmonic.Spatial (point index Lift)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {η α ε M R : ℝ} {L : ℕ} {a b : Point 2 → ℝ}


theorem ae_ne (z : Point 2) : ∀ᵐ p : Point 2, p ≠ z := by
  have h : (volume : Measure (Point 2)) {z} = 0 := measure_singleton z
  exact measure_eq_zero_iff_ae_notMem.mp h

/-- Almost every pair of points is distinct and avoids the origin. -/
theorem ae_apart : ∀ᵐ X : Fin 2 → Point 2, X 0 ≠ X 1 ∧ X 0 ≠ 0 ∧ X 1 ≠ 0 := by
  have h : ∀ᵐ p : Point 2 × Point 2 ∂volume.prod volume, p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    filter_upwards [ae_off_diagonal,Measure.quasiMeasurePreserving_fst.ae (ae_ne 0),
      Measure.quasiMeasurePreserving_snd.ae (ae_ne 0)] with p h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have h' := (volume_preserving_finTwoArrow (Point 2)).quasiMeasurePreserving.ae h
  filter_upwards [h'] with X hX
  exact hX

/-- The exact value of a tripod at the origin gives the product form for all windows. -/
def Forked (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (α : ℝ) : Prop :=
  ∀ p q x : Point 2, p ≠ q → p ≠ x → q ≠ x → tripod ν U v p q x =
    2*α*(profile ν (U:Filter ι) v .magnetic (p-x)*profile ν (U:Filter ι) v .magnetic (q-x))

theorem forked_legs (hT : Forked ν U v α) (a b : Point 2 → ℝ) :
    legsValue ν U v a b 0 = 2*α*(magnet ν U v a 0*magnet ν U v b 0) := by
  let g := profile ν (U:Filter ι) v .magnetic
  let H (p : Point 2 × Point 2) : ℝ := (a p.1*g (p.1-0))*(b p.2*g (p.2-0))
  have h₁ : legsValue ν U v a b 0 = ∫ X : Fin 2 → Point 2, 2*α*H (X 0,X 1) := by
    rw [legsValue,gaze]
    refine integral_congr_ae ?_
    filter_upwards [ae_apart] with X ⟨h₁,h₂,h₃⟩
    have h := hT (X 0) (X 1) 0 h₁ h₂ h₃
    rw [tripod] at h
    have hX : (Sum.elim ![X 0,X 1] fun _ : Unit => (0:Point 2)) = Sum.elim X fun _ => 0 := by
      congr 1
      funext i; fin_cases i <;> rfl
    rw [hX] at h
    change (∏ k, (![a,b] : Fin 2 → Point 2 → ℝ) k (X k))*_ = _
    rw [h,Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,H,g]
    ring
  have h₂ : (∫ X : Fin 2 → Point 2, H (X 0,X 1)) = ∫ p : Point 2 × Point 2, H p ∂volume.prod volume :=
    (volume_preserving_finTwoArrow (Point 2)).integral_comp' H
  have h₃ := integral_prod_mul (μ := (volume : Measure (Point 2))) (ν := (volume : Measure (Point 2)))
    (fun p => a p*g (p-0)) fun p => b p*g (p-0)
  rw [h₁,integral_const_mul,h₂,h₃]
  rfl

variable (W : World ν η U v)
include W

theorem origin_cross (hT : Forked ν U v α) (ha : Continuous a) (hb : Continuous b) (hA : Bump a M L) (hB : Bump b M L) :
    Tendsto (fun i => smear ν (v i) ![a,b] crossLabel fun _ => 0) U (𝓝 (2*α*(magnet ν U v a 0*magnet ν U v b 0))) := by
  rw [← forked_legs hT]
  exact (wide_legs W ha hb hA hB).2

/-- Two legs at converging sites. -/
theorem site_cross (hT : Forked ν U v α) (ha : Continuous a) (hb : Continuous b) (hA : Bump a M L) (hB : Bump b M L)
    {x : ι → Site} {X : Point 2} (hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X)) :
    Tendsto (fun i => smear ν (v i) ![a,b] crossLabel fun _ => x i) U (𝓝 (2*α*(magnet ν U v a X*magnet ν U v b X))) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (‖X‖+1)
  have hJ' : ‖X‖ ≤ J := by linarith only [hJ]
  let P (k : Fin 2) (Y : Point 2) : ℝ := (![a,b] : Fin 2 → Point 2 → ℝ) k Y
  have hP (k : Fin 2) : Bump (P k) M L := by fin_cases k; exacts [hA,hB]
  have hPc (k : Fin 2) : Continuous (P k) := by fin_cases k; exacts [ha,hb]
  have hM : 0 ≤ M := (hA.nonneg 0).trans (hA.upper 0)
  have h₀ := origin_cross W hT (ha.comp (continuous_id.add continuous_const)) (hb.comp (continuous_id.add continuous_const))
    (shift_bump hA hJ') (shift_bump hB hJ')
  have h₁ := origin_cross W hT (cap_continuous (L+J)) (cap_continuous (L+J)) (cap_bump (L+J)) (cap_bump (L+J))
  have e₀ : (fun (k : Fin 2) Y => P k (Y+X)) = ![fun Y => a (Y+X),fun Y => b (Y+X)] := by
    funext k; fin_cases k <;> rfl
  have e₁ : (fun _ : Fin 2 => cap (L+J)) = ![cap (L+J),cap (L+J)] := by funext k; fin_cases k <;> rfl
  refine site_limit (p := P) W.joint.free hP crossLabel hx hJ (K := 2*α*(magnet ν U v (cap (L+J)) 0*magnet ν U v (cap (L+J)) 0)+1)
    ?_ ?_ fun ε hε => ?_
  · rw [e₀,← magnet_shift a,← magnet_shift b]; exact h₀
  · rw [e₁]; exact (h₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun i hi => hi.le
  · let δ := ε/(2*(M+1))
    have hδ : 0 < δ := by positivity
    filter_upwards [shift_close (hPc 0) (hP 0) hx hδ,shift_close (hPc 1) (hP 1) hx hδ,Metric.tendsto_nhds.mp hx 1 one_pos] with i i₀ i₁ h₄ Y
    have hN : ‖point (v i) (x i)‖ ≤ J := by
      rw [dist_eq_norm] at h₄
      have := norm_sub_norm_le (point (v i) (x i)) X
      linarith only [this,h₄,hJ]
    rw [Fin.prod_univ_two,Fin.prod_univ_two,Fin.prod_univ_two]
    by_cases hY : ‖Y 0‖ ≤ (L+J:ℕ) ∧ ‖Y 1‖ ≤ (L+J:ℕ)
    · rw [cap_one hY.1,cap_one hY.2,mul_one,mul_one]
      refine (product_close ((hP 0).nonneg _) ((hP 1).nonneg _) hM hδ.le (i₀ _) (i₁ _) ((hP 0).upper _) ((hP 1).upper _)).trans ?_
      simp only [δ]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg hM hε.le,hε]
    · have far (k : Fin 2) (hk : ¬‖Y k‖ ≤ (L+J:ℕ)) : P k (Y k+point (v i) (x i)) = 0 ∧ P k (Y k+X) = 0 :=
        ⟨by by_contra h; exact hk ((shift_bump (hP k) hN).support (Y k) h),
          by by_contra h; exact hk ((shift_bump (hP k) hJ').support (Y k) h)⟩
      have hz : P 0 (Y 0+point (v i) (x i))*P 1 (Y 1+point (v i) (x i))-P 0 (Y 0+X)*P 1 (Y 1+X) = 0 := by
        rcases not_and_or.mp hY with h | h
        · rw [(far 0 h).1,(far 0 h).2]; ring
        · rw [(far 1 h).1,(far 1 h).2]; ring
      rw [hz,abs_zero]
      exact mul_nonneg hε.le (mul_nonneg ((cap_bump (L+J)).nonneg _) ((cap_bump (L+J)).nonneg _))

/-- One leg window, uniformly on every ball. -/
theorem uniform_leg (ha : Continuous a) (hA : Bump a M L) (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U, ∀ x : Site, ‖point (v i) x‖ ≤ R →
      |smear ν (v i) (fun _ : Unit => a) armLabel (fun _ => x)-magnet ν U v a (point (v i) x)| ≤ ε :=
  moving_uniform (s := fun i x => smear ν (v i) (fun _ : Unit => a) armLabel fun _ => x) W.joint.grows
    (fun _ _ hx => site_leg W ha hA hx) R hε

/-- Two leg windows at one double, uniformly on every ball. -/
theorem uniform_cross (hT : Forked ν U v α) (ha : Continuous a) (hb : Continuous b) (hA : Bump a M L) (hB : Bump b M L)
    (R : ℝ) (hε : 0 < ε) : ∀ᶠ i in U, ∀ x : Site, ‖point (v i) x‖ ≤ R →
      |smear ν (v i) ![a,b] crossLabel (fun _ => x)-2*α*(magnet ν U v a (point (v i) x)*magnet ν U v b (point (v i) x))| ≤ ε :=
  moving_uniform (Φ := fun X => 2*α*(magnet ν U v a X*magnet ν U v b X))
    (s := fun i x => smear ν (v i) ![a,b] crossLabel fun _ => x) W.joint.grows
    (fun _ _ hx => site_cross W hT ha hb hA hB hx) R hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
