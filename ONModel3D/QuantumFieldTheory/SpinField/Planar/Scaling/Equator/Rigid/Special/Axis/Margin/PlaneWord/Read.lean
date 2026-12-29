module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.ProductLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step

/-! The shifted time-zero traces are the joint-moment limits of the corresponding Euclidean slabs. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Critical Filter MeasureTheory NonGaussian Collision
open Critical.Rotation (Plane)
open Recovery.Plane (stationary space)
open Recovery.Plane.Embedding (pull)
open Selection.Letter.Packet.Field.Annulus (move)
open NonGaussian.Pairing (axisKernel pairSum sameColor tendsto_sameColor WordBound)
open Probe (placed placed_apply placed_nonneg copies)
open scoped ContDiff Topology InnerProductSpace BigOperators

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {z : Spacing → Spacing} {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))

include hν hS ha hl in
theorem placed_inMeasure (hm : RepresentsMoments Q M) (i : Fin (2 : ℕ+)) (s : ℝ)
    {F : ℕ → RealTest} {Y : space Q} {X : Field 2 → ℝ}
    (hY : Tendsto (fun n => Color.fieldLeg hm i (F n)) atTop (𝓝 Y.val))
    (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) :
    TendstoInMeasure Q.toMeasure (fun n w => w (componentTest i (placed (F n) s))) atTop
      (fun w => X (move (Pi.single 0 s) w)) := by
  let h := stationary hν hS ha hl (Pi.single 0 s)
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

private theorem word_square (hm : RepresentsMoments Q M) (hw : WordBound Q)
    {k : ℕ} (l : Fin k → Fin 2) (F : Fin k → RealTest) (hf : ∀ i x, 0 ≤ F i x) :
    Integrable (fun w : Field 2 => (∏ i, w (componentTest (l i) (F i)))^2) Q.toMeasure ∧
    (∫ w, (∏ i, w (componentTest (l i) (F i)))^2 ∂Q.toMeasure) ≤
      pairSum (sameColor (l ∘ copies k) (fun i j => axisKernel Q F (copies k i) (copies k j))) Finset.univ := by
  let T := fun i => F (copies k i)
  let L := l ∘ copies k
  have hi := (hm (k+k) L T).1
  have he := (hw.comparison L (f := T) (fun i => hf (copies k i))).2
  have hfun : (fun w : Field 2 => ∏ i, w (componentTest (L i) (T i))) =
      (fun w => (∏ i, w (componentTest (l i) (F i)))^2) := by
    funext w
    rw [Fin.prod_univ_add]
    simp only [T,L,Function.comp_apply,copies,Fin.append_left,Fin.append_right,id_eq,pow_two]
  rw [← hfun]
  exact ⟨hi,he⟩

variable (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0 : ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    {k : ℕ} (l : Fin k → Fin 2) (t : Fin k → ℝ)
    {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))

include hν hS ha hl hp hQ hm hq h₂ hy hd in
theorem placed_square_bound (hn : ∀ i x, 0 ≤ ψ i x) :
    ∃ R : ℝ, ∀ n,
      Integrable (fun w : Field 2 => (∏ i, w (componentTest (l i)
        (placed (slabTest n (hψ i) (hc i)) (t i))))^2) Q.toMeasure ∧
      (∫ w, (∏ i, w (componentTest (l i)
        (placed (slabTest n (hψ i) (hc i)) (t i))))^2 ∂Q.toMeasure) ≤ R := by
  choose Y hY using fun i => slab_trace_exists hν hS ha hl hp hQ hm (hψ i) (hc i) hq h₂ hy hd
  let F (n : ℕ) (i : Fin k) := placed (slabTest n (hψ i) (hc i)) (t i)
  let V (i : Fin k) := pull (stationary hν hS ha hl (Pi.single 0 (t i)))
  have ht (i : Fin k) : Tendsto (fun n => fieldLeg hm (F n i)) atTop (𝓝 (V i (Y i).val)) := by
    refine (((V i).continuous.tendsto _).comp (hY i)).congr fun n => ?_
    exact fieldLeg_timeShift hν hS ha hl hm _ (t i)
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
  obtain ⟨hi,hb⟩ := word_square hm (Thermal.Bond.cluster_wick hν hS hp hQ) l (F n)
    (fun i => placed_nonneg (hψ i) (hc i) (hn i) n (t i))
  exact ⟨hi,hb.trans (hR (Set.mem_range_self n))⟩

include hν hS ha hl hp hQ hq h₂ hy hd in
/-- Raw Euclidean words with arbitrarily chosen spin components converge to the actual translated time-zero readings. -/
theorem placed_moment_limit (hn : ∀ i x, 0 ≤ ψ i x)
    {Y : Fin k → space Q} {X : Fin k → Field 2 → ℝ}
    (hY : ∀ i, Tendsto (fun n => Color.fieldLeg hm (l i) (slabTest n (hψ i) (hc i)))
      atTop (𝓝 (Y i).val))
    (hX : ∀ i, ⇑(Y i).val =ᵐ[Q.toMeasure] fun w => (X i w : ℂ)) :
    Integrable (fun w => ∏ i, X i (move (Pi.single 0 (t i)) w)) Q.toMeasure ∧
    Tendsto (fun n => ∫ w, ∏ i, w (componentTest (l i)
      (placed (slabTest n (hψ i) (hc i)) (t i))) ∂Q.toMeasure) atTop
      (𝓝 (∫ w, ∏ i, X i (move (Pi.single 0 (t i)) w) ∂Q.toMeasure)) := by
  obtain ⟨R,hR⟩ := placed_square_bound hν hS ha hl hp hQ hm hq h₂ hy hd l t hψ hc hn
  exact integral_product_limit (fun n i => (continuous_eval_const _).aestronglyMeasurable)
    (fun i => placed_inMeasure hν hS ha hl hm (l i) (t i) (hY i) (hX i)) hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end
