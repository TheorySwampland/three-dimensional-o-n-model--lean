module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Variable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Traces
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.WordBound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic

/-! A product of ordered clipped readings converges to the separated
field moment. A bounded second moment suffices for removing the cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Recovery.Plane (space)
open Recovery.Plane.Embedding (pull)
open Selection.Letter.Packet.Field.Annulus (move)
open NonGaussian.Pairing (axisKernel tendsto_sameColor)
open NonGaussian.Charge.Truncation (clip)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin
open Equator.Rigid.Special.Axis.Probe (placed placed_apply placed_nonneg copies)
open QFTInfra.WightmanAxiom
open scoped ContDiff Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    (hS : IsRawField S) (hQ : Q ∈ family S)

include hS hQ

private theorem placed_inMeasure (hm : RepresentsMoments Q M) (i : Fin (2 : ℕ+)) (s : ℝ)
    {F : ℕ → RealTest} {Y : space Q} {X : Field 2 → ℝ}
    (hY : Tendsto (fun n => Color.fieldLeg hm i (F n)) atTop (𝓝 Y.val))
    (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) :
    TendstoInMeasure Q.toMeasure (fun n w => w (componentTest i (placed (F n) s))) atTop
      (fun w => X (move (Pi.single 0 s) w)) := by
  let h := stationary hS hQ (Pi.single 0 s)
  let P := pull h
  let R := Complex.reCLM.compLpL 2 Q.toMeasure
  have hRead {x : Lp ℂ 2 Q.toMeasure} {b : Field 2 → ℝ}
      (hb : ⇑x =ᵐ[Q.toMeasure] fun w => (b w : ℂ)) :
      ⇑(R (P x)) =ᵐ[Q.toMeasure] fun w => b (move (Pi.single 0 s) w) := by
    have he := (Lp.coeFn_compMeasurePreserving x h).trans (h.quasiMeasurePreserving.ae_eq_comp hb)
    exact (Complex.reCLM.coeFn_compLp' (P x)).trans (he.mono fun w hw => by
      change (P x w).re = _
      exact (congrArg Complex.re hw).trans (Complex.ofReal_re _))
  have ht := (R.continuous.tendsto (P Y.val)).comp ((P.continuous.tendsto _).comp hY)
  refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun n => ?_) (hRead hX)
  refine (hRead (Color.fieldLeg_apply hm i (F n))).trans (.of_forall fun w => ?_)
  exact (placed_apply i (F n) s w).symm

variable (hm : RepresentsMoments Q M)
    {k : ℕ} (l : Fin k → Fin 2) (t : Fin k → ℝ)
    {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))

include hm in
private theorem placed_square_bound (hn : ∀ i x, 0 ≤ ψ i x)
    {Y : Fin k → space Q}
    (hY : ∀ i, Tendsto (fun n => fieldLeg hm (slabTest n (hψ i) (hc i))) atTop (𝓝 (Y i).val)) :
    ∃ R : ℝ, ∀ n,
      Integrable (fun w : Field 2 => (∏ i, w (componentTest (l i)
        (placed (slabTest n (hψ i) (hc i)) (t i))))^2) Q.toMeasure ∧
      (∫ w, (∏ i, w (componentTest (l i)
        (placed (slabTest n (hψ i) (hc i)) (t i))))^2 ∂Q.toMeasure) ≤ R := by
  let F (n : ℕ) (i : Fin k) := placed (slabTest n (hψ i) (hc i)) (t i)
  let V (i : Fin k) := pull (stationary hS hQ (Pi.single 0 (t i)))
  have ht (i : Fin k) : Tendsto (fun n => fieldLeg hm (F n i)) atTop (𝓝 (V i (Y i).val)) := by
    refine (((V i).continuous.tendsto _).comp (hY i)).congr fun n => ?_
    exact Lift.fieldLeg_timeShift hS hQ hm _ (t i)
  have hC (i j : Fin k) :
      Tendsto (fun n => axisKernel Q (F n) i j)
        atTop (𝓝 (⟪V i (Y i).val,V j (Y j).val⟫_ℂ).re) := by
    refine ((Complex.continuous_re.tendsto _).comp ((ht i).inner (𝕜 := ℂ) (ht j))).congr fun n => ?_
    change (⟪fieldLeg hm (F n i),fieldLeg hm (F n j)⟫_ℂ).re = _
    rw [fieldLeg_inner,Complex.ofReal_re]
    rfl
  obtain ⟨R,hR⟩ := (tendsto_sameColor (l ∘ copies k)
    (fun i j => hC (copies k i) (copies k j)) Finset.univ).bddAbove_range
  refine ⟨R,fun n => ?_⟩
  obtain ⟨hi,hb⟩ := Margin.PlaneWord.word_square hm (wordBound hS hQ) l (F n)
    (fun i => placed_nonneg (hψ i) (hc i) (hn i) n (t i))
  exact ⟨hi,hb.trans (hR (Set.mem_range_self n))⟩

theorem clipped_moment {W : JointDistribution 2 (Fin 2)} (hM : Reconstructs Q M W)
    (T : Probe.Traces hM.1) (b : Fin k → Probe.Letter) {t : Fin k → ℝ}
    (ht : StrictMono t) {z : ℕ → Fin k → ℝ} (hz : ∀ n i, 0 < z n i)
    (hu : ∀ i, Tendsto (fun n => z n i) atTop atTop) :
    Tendsto (fun n => ∫ w, ∏ i, clip (z n i)
      (T.read (b i).color (b i).level (b i).point.2 (move (Pi.single 0 (t i)) w)) ∂Q.toMeasure)
      atTop (𝓝 (∫ x : Fin k → Plane, Equator.Magnetic.kernel Q k (fun i => (b i).color)
        (fun i => Reading.event.symm (t i,x i)) * ∏ i, (b i).plane (x i))) := by
  let l (i : Fin k) := (b i).color
  have hψ (i : Fin k) := (b i).plane_smooth
  have hc (i : Fin k) := (b i).plane_compact
  obtain ⟨R,hR⟩ := placed_square_bound hS hQ hM.1 l t hψ hc (fun i => (b i).plane_nonneg)
    (fun i => T.reference (b i).level (b i).point.2)
  have he (i : Fin k) := placed_inMeasure hS hQ hM.1 (l i) (t i)
    (T.limit (l i) (b i).level (b i).point.2) (T.real (l i) (b i).level (b i).point.2)
  obtain ⟨hi,hlim⟩ := Margin.PlaneWord.integral_product_limit
    (fun n i => (continuous_eval_const _).aestronglyMeasurable) he hR
  obtain ⟨_,hk,_⟩ := FirstZero.Ball.exists_analytic hM
  have hv := Margin.PlaneWord.kernel_word_limit hM.1 (Equator.Magnetic.represents hM.1 hk)
    l ht.injective hψ hc
  have hl := Margin.PlaneWord.integral_product_clip_variable
    (fun i => (he i).aestronglyMeasurable fun _ => (continuous_eval_const _).aestronglyMeasurable)
    hi z hz hu
  rw [tendsto_nhds_unique hlim hv] at hl
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
