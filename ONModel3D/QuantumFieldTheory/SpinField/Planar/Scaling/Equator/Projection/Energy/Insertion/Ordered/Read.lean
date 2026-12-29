module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Chain.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Continuation.Approximation

/-! Evaluate the joint Wick kernel on a common ordered time contour.
At real arguments the ordered product gives precisely the unscaled
Euclidean reading. The complex links remain contractions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered

open Critical Critical.Rotation QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom QFTInfra.WickRotationReconstruction
open Complex Set Metric
open Equator.Magnetic (kernel)
open Thermal.Crossing.Coulomb (Chart)
open scoped InnerProductSpace

variable {k : ℕ} {X : Config 2 (k+1)} {ε R : ℝ} {Q : FieldLaw 2}

private theorem agree (he : 0 < ε) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (domain X ε)) (hg : DifferentiableOn ℂ g (domain X ε))
    (h : ∀ r : ℝ, (r:ℂ) ∈ domain X ε → f r = g r) :
    f (-I) = g (-I) := by
  let U := domain X (ε/2) ∩ ball (0:ℂ) 2
  have ho : IsOpen U := (domain_open _ _).inter isOpen_ball
  have hc : Convex ℝ U := (domain_convex _ _).inter (convex_ball _ _)
  have h₀ : 0 ∈ U := ⟨domain_zero X (half_pos he),mem_ball_self (by norm_num)⟩
  have hz : -I ∈ U := ⟨domain_end X (half_pos he),by simp⟩
  have hu : closure U ⊆ domain X ε := by
    intro z hz i
    have hd : IsClosed {w : ℂ | |w.re * X i 0| ≤ ε/2/4} :=
      isClosed_le (continuous_re.mul continuous_const).abs continuous_const
    have hp : |z.re * X i 0| ≤ ε/2/4 :=
      closure_minimal (s := U) (fun _ hw => (hw.1 i).le) hd hz
    linarith only [hp,he]
  have hk := (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset
    isClosed_closure (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
      isClosed_closedBall : closure U ⊆ _)
  have hd := hf.sub hg
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hd.continuousOn.mono hu)
  have hs : U ⊆ domain X ε := subset_closure.trans hu
  by_contra hne
  have hp : 0 < ‖f (-I) - g (-I)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb : 0 < |C|+1 := by positivity
  obtain ⟨n,t,a,ht,hw⟩ := Continuation.approximate ho hc.isPreconnected h₀ hz
    (div_pos (half_pos hp) hb)
  have hh := hw (fun w => f w - g w) _ hb (hd.mono hs)
    (fun w h => (hC w (subset_closure h)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  simp only [h _ (hs (ht _)),sub_self,mul_zero,Finset.sum_const_zero,sub_zero,
    div_mul_cancel₀ _ hb.ne'] at hh
  linarith only [hp,hh]

theorem read (hchart : Chart (kernel Q)) (he : 0 < ε) (hR : 0 < R)
    (hb : ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n),
      (∀ a b, a ≠ b → ε/2 ≤ |x a 0 - x b 0|) → |kernel Q n l x| ≤ R^n)
    (l : Fin (k+1) → Fin 2) {F : ComplexConfig 2 (k+1) → ℂ}
    (hf : DifferentiableOn ℂ F (forwardTube 2 (k+1)))
    (hs : EqOn (fun y => F (wickRotate y)) (fun y => (kernel Q (k+1) l y : ℂ))
      (orderedPositiveTimeRegion 2 (k+1))) (X : Config 2 (k+1)) :
    ‖F (approach X (steps (k+1)) ε)‖ ≤ R^(k+1) := by
  obtain ⟨M,K,c,hc,hr,hd,hK⟩ := hchart
  obtain ⟨V,A,hn,ha⟩ := realize hr hd hc hK (half_pos he) hR hb
  let G (z : ℂ) := (c:ℂ)^(k+1) *
    ⟪V.vacuum,vector V A (ε/2) k l (gap X ε z) (spatial X)⟫_ℂ
  have hg : DifferentiableOn ℂ G (domain X ε) := by
    have hu := (holomorphic V A (ε/2) k l (spatial X)).comp
      (gap_diff X ε).differentiableOn (s := domain X ε) (fun _ hz => gap_mem he hz)
    exact (differentiableOn_const _).mul
      ((innerSL ℂ V.vacuum).differentiable.comp_differentiableOn hu)
  have hf' : DifferentiableOn ℂ (F ∘ path X ε) (domain X ε) :=
    hf.comp (path_diff X ε).differentiableOn (fun _ hz => path_forward he hz)
  have heq (r : ℝ) (hz : (r:ℂ) ∈ domain X ε) : (F ∘ path X ε) r = G r := by
    have hslice : F (wickRotate (slice X ε r)) = kernel Q (k+1) l (slice X ε r) :=
      hs (ordered he hz)
    unfold G
    erw [Function.comp_apply,path_real,hslice,hK _ _ _ (real_chart he hz),
      ofReal_mul,ofReal_pow,value V A hd he ha l hz]
  have hfinal := agree he hf' hg heq
  rw [Function.comp_apply,path_end] at hfinal
  rw [hfinal]
  unfold G
  rw [norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hc.le]
  have hv := estimate V A (ε/2) (div_pos hR hc).le hn k l _ (spatial X)
    (gap_mem he (domain_end X he))
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _)
    (pow_nonneg hc.le _)).trans ?_
  rw [V.norm_vacuum,one_mul]
  refine (mul_le_mul_of_nonneg_left hv (pow_nonneg hc.le _)).trans_eq ?_
  rw [← mul_pow,mul_div_cancel₀ _ hc.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered
