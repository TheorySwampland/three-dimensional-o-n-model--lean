module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTraceReal

/-! The first-component time-zero trace gives the trace of each component by spin symmetry. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Recovery.Plane (space planeSpace)
open Recovery.Plane.Embedding (pull)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open scoped ContDiff Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {ψ : Plane → ℝ} {q : ℝ}

private theorem component_memLp (hm : RepresentsMoments Q M) (i : Fin (2 : ℕ+)) (F : RealTest) :
    MemLp (fun w : Field 2 => (w (componentTest i F) : ℂ)) 2 Q.toMeasure := by
  have hc : Continuous (fun w : Field 2 => (w (componentTest i F) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_eval_const (componentTest i F))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simpa only [Fin.prod_univ_two,← sq] using (hm 2 (fun _ => i) (fun _ => F)).1

/-- The L² vector of a Euclidean real test in the chosen spin component. -/
def fieldLeg (hm : RepresentsMoments Q M) (i : Fin (2 : ℕ+)) (F : RealTest) :
    Lp ℂ 2 Q.toMeasure :=
  (component_memLp hm i F).toLp _

theorem fieldLeg_apply (hm : RepresentsMoments Q M) (i : Fin (2 : ℕ+)) (F : RealTest) :
    ⇑(fieldLeg hm i F) =ᵐ[Q.toMeasure] fun w => (w (componentTest i F) : ℂ) :=
  (component_memLp hm i F).coeFn_toLp

theorem fieldLeg_rotate (hm : RepresentsMoments Q M) (ho : OrthogonalLaw Q)
    (i : Fin (2 : ℕ+)) (F : RealTest) :
    pull (fieldRotate_preserving ho (frame i)) (Margin.fieldLeg hm F) = fieldLeg hm i F := by
  let h := fieldRotate_preserving ho (frame i)
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp (Margin.fieldLeg_apply hm F)).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (fieldLeg_apply hm i F).symm
  funext w
  simp only [Function.comp_apply,Margin.fieldRead,fieldRotate_apply,frame_component]

theorem trace_rotate (hm : RepresentsMoments Q M) (ho : OrthogonalLaw Q)
    (i : Fin (2 : ℕ+)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun n => Margin.fieldLeg hm (slabTest n hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : Measurable[zeroRecord] X)
    (hR : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) :
    ∃ Z : space Q, Tendsto (fun n => fieldLeg hm i (slabTest n hψ hc)) atTop (𝓝 Z.val) ∧
      Measurable[zeroRecord] (X ∘ fieldRotate (frame i)) ∧
      ⇑Z.val =ᵐ[Q.toMeasure] fun w => (X (fieldRotate (frame i) w) : ℂ) := by
  let h := fieldRotate_preserving ho (frame i)
  let P := pull h
  have ha : ⇑(P Y.val) =ᵐ[Q.toMeasure] fun w => (X (fieldRotate (frame i) w) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving Y.val h).trans (h.quasiMeasurePreserving.ae_eq_comp hR)
  have hmeas : Measurable[zeroRecord] (X ∘ fieldRotate (frame i)) :=
    hX.comp (fieldRotate_zeroRecord (frame i))
  have hC : Measurable[zeroRecord] (fun w => (X (fieldRotate (frame i) w) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hmeas
  have hplane : P Y.val ∈ planeSpace Q :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hC.stronglyMeasurable.aestronglyMeasurable.congr ha.symm)
  refine ⟨⟨P Y.val,hplane⟩,?_,hmeas,ha⟩
  refine ((P.continuous.tendsto _).comp hY).congr fun n => ?_
  exact fieldLeg_rotate hm ho i (slabTest n hψ hc)

theorem slab_trace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S z (a j)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ t > (0 : ℝ), line Q t ≤ line Q 1 * t ^ (-q))
    (i : Fin (2 : ℕ+)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ (Y : space Q) (X : Field 2 → ℝ), Measurable[zeroRecord] X ∧
      (⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) ∧
      Tendsto (fun n => fieldLeg hm i (slabTest n hψ hc)) atTop (𝓝 Y.val) := by
  obtain ⟨Y,hY⟩ := slab_trace_exists hν hS ha hl hp hQ hm hψ hc hq h₂ hy hd
  obtain ⟨X,hX,hR⟩ := slab_trace_real hm hψ hc hY
  obtain ⟨Z,hZ,hM,hV⟩ := trace_rotate hm (cluster_orthogonal hν hS hQ) i hψ hc hY hX.measurable hR
  exact ⟨Z,_,hM,hV,hZ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color
end
