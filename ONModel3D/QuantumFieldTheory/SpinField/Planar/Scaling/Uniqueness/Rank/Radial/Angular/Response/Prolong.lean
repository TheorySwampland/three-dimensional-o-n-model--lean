module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Probed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Coordinates
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Extend a response by ignoring a trailing block of coordinates.
The cost is multiplied by the volume of the unused block. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open Critical QFTInfra.Foundation
open scoped Topology


variable {n m : ℕ} {D U : Set (Point 2)} {f : Config 2 n → ℝ}

def head (m : ℕ) (f : Config 2 n → ℝ) (z : Config 2 (n+m)) :=
  f (fun i => z (Fin.castAdd m i))

theorem head_append (m : ℕ) (f : Config 2 n → ℝ) (p : Config 2 n × Config 2 m) :
    head m f (Fin.append p.1 p.2) = f p.1 := by
  simp only [head,Fin.append_left]

private theorem embedding (hD : IsCompact D) (n m : ℕ) :
    MeasurableEmbedding (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  refine (append (volume.restrict D) n m).measurable.measurableEmbedding ?_
  intro p q hp
  apply Prod.ext
  · funext i
    simpa only [Fin.append_left] using congrFun hp (Fin.castAdd m i)
  · funext i
    simpa only [Fin.append_right] using congrFun hp (Fin.natAdd n i)

theorem head_mem (hD : IsCompact D) (hf : MemLp f 2 (domain D n)) (m : ℕ) :
    MemLp (head m f) 2 (domain D (n+m)) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have ha : MeasurePreserving (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2)
      ((domain D n).prod (domain D m)) (domain D (n+m)) := append _ n m
  rw [← ha.map_eq,(embedding hD n m).memLp_map_measure_iff]
  simpa only [Function.comp_def,head_append] using hf.comp_fst (domain D m)

theorem head_cost (hD : IsCompact D) (_hf : MemLp f 2 (domain D n)) (m : ℕ) :
    cost (domain D (n+m)) (head m f) = cost (domain D n) f * (domain D m).real Set.univ := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have ha : MeasurePreserving (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2)
      ((domain D n).prod (domain D m)) (domain D (n+m)) := append _ n m
  rw [cost,← ha.integral_comp (embedding hD n m)]
  simp only [head_append]
  rw [integral_fun_fst (fun x => f x ^ 2),smul_eq_mul,mul_comm,cost]

private theorem factor (hD : IsCompact D) (g : Fin (n+m) → RealTest) (f : Config 2 n → ℝ) :
    (∫ z, head m f z * tensor g z ∂domain D (n+m)) =
      (∫ x, f x * tensor (g ∘ Fin.castAdd m) x ∂domain D n) *
      ∫ y, tensor (g ∘ Fin.natAdd n) y ∂domain D m := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have ha : MeasurePreserving (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2)
      ((domain D n).prod (domain D m)) (domain D (n+m)) := append _ n m
  rw [← ha.integral_comp (embedding hD n m),← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [head_append,tensor]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,Function.comp_apply,mul_assoc]

theorem Probed.prolong {ι : Type*} {l : Filter ι} {F : ι → Config 2 n → ℝ}
    (h : Probed l D U F f) (m : ℕ) :
    Probed l D U (fun i => head m (F i)) (head m f) := by
  refine ⟨h.compact,h.opened,?_,?_,?_⟩
  · exact h.continuous.comp (continuous_pi fun i => continuous_apply (Fin.castAdd m i)).continuousOn
      (fun _ hz => ⟨hz.1.comp (Fin.castAdd_injective n m),fun i => hz.2 _⟩)
  · obtain ⟨M,hM⟩ := h.bounded
    refine ⟨M * (domain D m).real Set.univ,hM.mono fun i hi => ⟨head_mem h.compact hi.1 m,?_⟩⟩
    rw [head_cost h.compact hi.1]
    exact mul_le_mul_of_nonneg_right hi.2 measureReal_nonneg
  · intro g hg
    have hu : Trial U (g ∘ Fin.castAdd m) :=
      ⟨fun i => hg.compact _,fun i => hg.inside _,fun _ _ hij =>
        hg.separated ((Fin.castAdd_injective n m).ne hij)⟩
    simp only [factor h.compact]
    exact (h.tested _ hu).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
