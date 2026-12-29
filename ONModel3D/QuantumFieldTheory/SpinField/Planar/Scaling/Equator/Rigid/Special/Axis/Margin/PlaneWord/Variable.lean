module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The real cutoff may be removed independently at each insertion of a finite word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Collision
open Critical.Rotation (Plane)
open Recovery.Plane (space)
open Selection.Letter.Packet.Field.Annulus (move)
open QFTInfra.WightmanAxiom
open NonGaussian.Charge.Truncation (clip continuous_clip clip_eq abs_clip_le)
open scoped ContDiff Topology BigOperators

theorem integral_product_clip_variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {v : I → Ω → ℝ} (hm : ∀ i, AEStronglyMeasurable (v i) μ)
    (hi : Integrable (fun w => ∏ i, v i w) μ)
    (c : ℕ → I → ℝ) (hc : ∀ n i, 0 < c n i)
    (hc' : ∀ i, Tendsto (fun n => c n i) atTop atTop) :
    Tendsto (fun n => ∫ w, ∏ i, clip (c n i) (v i w) ∂μ)
      atTop (𝓝 (∫ w, ∏ i, v i w ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => ‖∏ i, v i w‖)
    (fun n => ?_) hi.norm (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · rw [show (fun w => ∏ i, clip (c n i) (v i w)) = ∏ i, (fun w => clip (c n i) (v i w)) from
      funext fun w => (Finset.prod_apply w Finset.univ (fun i x => clip (c n i) (v i x))).symm]
    exact Finset.aestronglyMeasurable_prod _ fun i _ =>
      (continuous_clip (c n i)).comp_aestronglyMeasurable (hm i)
  · simp only [norm_prod,Real.norm_eq_abs]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clip_le (hc n i).le _
  refine tendsto_finsetProd _ fun i _ => tendsto_const_nhds.congr' ?_
  filter_upwards [(hc' i).eventually_ge_atTop |v i w|] with n hn
  exact (clip_eq hn).symm

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {z : Spacing → Spacing} {q : ℝ} {k : ℕ}

theorem separated_moment_clip_variable
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : Reconstructs Q M W)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0 : ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    (l : Fin k → Fin 2) {t : Fin k → ℝ} (ht : StrictMono t)
    {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψc : ∀ i, HasCompactSupport (ψ i))
    (hn : ∀ i x, 0 ≤ ψ i x) {Y : Fin k → space Q} {X : Fin k → Field 2 → ℝ}
    (hY : ∀ i, Tendsto (fun n => Color.fieldLeg hm.1 (l i) (slabTest n (hψ i) (hψc i)))
      atTop (𝓝 (Y i).val))
    (hX : ∀ i, ⇑(Y i).val =ᵐ[Q.toMeasure] fun w => (X i w : ℂ))
    (c : ℕ → Fin k → ℝ) (hc : ∀ n i, 0 < c n i)
    (hc' : ∀ i, Tendsto (fun n => c n i) atTop atTop) :
    Tendsto (fun n => ∫ w, ∏ i, clip (c n i) (X i (move (Pi.single 0 (t i)) w)) ∂Q.toMeasure)
      atTop (𝓝 (∫ x : Fin k → Plane,
        Equator.Magnetic.kernel Q k l (fun i => Reading.event.symm (t i,x i)) * ∏ i, ψ i (x i))) := by
  obtain ⟨hi,he⟩ := separated_moment hν hS ha hl hp hQ hm hq h₂ hy hd l ht hψ hψc hn hY hX
  rw [← he]
  refine integral_product_clip_variable (fun i => ?_) hi c hc hc'
  have hh := placed_inMeasure hν hS ha hl hm.1 (l i) (t i) (hY i) (hX i)
  exact hh.aestronglyMeasurable fun _ => (continuous_eval_const _).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end
