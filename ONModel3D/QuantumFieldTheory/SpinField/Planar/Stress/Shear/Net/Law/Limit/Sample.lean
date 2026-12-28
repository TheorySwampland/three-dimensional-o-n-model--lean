module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Trim

/-! Exact evaluation of the finite-dimensional law on the original
spin or magnetic probability space. Translation of the lattice root
leaves the score prior unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {T : Grid.Table I} {U : Table I} {e : Spacing}
    {u : Response.Test} {v : Site} {ρ : ProbabilityMeasure (Data I)}

omit [Fintype I] in
theorem measurable_read (ρ : ProbabilityMeasure (Data I)) (e : J → I)
    (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) :
    Measurable (read ρ e n i b) :=
  (measurable_meanMixed ρ (S := fun k : J × Fin 2 => signal (e k.1,k.2))
    (V := fun i => velocity (e i)) (fun _ => measurable_pi_apply _)
    (fun _ _ _ => measurable_pi_apply _) n i b).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem measurable_root (ρ : ProbabilityMeasure (Data I)) (D : Grid.Table I)
    (M : ℝ) (w : Weight I) : Measurable (root ρ D M w) := by
  have hm (n) : Measurable (layer ρ D M w n) := by
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => ?_)
    by_cases hi : Grid.Included D M n i
    · simp only [hi,ite_true]
      exact Finset.measurable_fun_sum _ fun b _ =>
        measurable_const.mul (measurable_read ρ id n i b)
    simp only [hi,ite_false]
    exact measurable_const
  exact (hm 2).add (hm 3)

omit [Fintype I] in
theorem measurable_outside : Measurable (outside (I := I)) :=
  (measurable_pi_apply _).mul (measurable_pi_apply _)

omit [Fintype I] in
theorem field_match (h : MeasurePreserving (field U u) μ.toMeasure ρ.toMeasure) :
    Match μ ρ (field U u) U.S U.V signal velocity :=
  ⟨h,fun _ => measurable_pi_apply _,fun _ _ _ => measurable_pi_apply _,
    fun _ _ => rfl,fun _ _ _ _ => rfl⟩

omit [Fintype I] in
theorem spin_match (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure) :
    Match ν ρ (spin T z e u v ∘ shiftSpin (-v)) T.signal T.velocity signal velocity := by
  have he (σ : SpinConfiguration 2) : shiftSpin v (shiftSpin (-v) σ) = σ := by
    funext y
    simp only [shiftSpin,← add_assoc,neg_add_cancel,zero_add]
  refine ⟨h.comp ((Threshold.reflected hν).1.stationary (-v)),
    fun _ => measurable_pi_apply _,fun _ _ _ => measurable_pi_apply _,?_,?_⟩
  · intro k σ
    change T.signal (k.1,k.2) (shiftSpin v (shiftSpin (-v) σ)) = _
    rw [he]
  · intro i b j σ
    change T.velocity i b j (shiftSpin v (shiftSpin (-v) σ)) = _
    rw [he]

theorem read_field (h : MeasurePreserving (field U u) μ.toMeasure ρ.toMeasure)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (ω : Field 2) :
    read ρ id n i b (field U u ω) = U.read μ n i b ω :=
  (field_match h).mean_eq n i b ω

theorem root_field (h : MeasurePreserving (field U u) μ.toMeasure ρ.toMeasure)
    (M : ℝ) (w : Weight I) (ω : Field 2) :
    root ρ U.layout M w (field U u ω) = U.rootRead μ M w ω := by
  simp only [root,layer,Table.rootRead,Table.layer,read_field h]

theorem ordinary_eq (h : MeasurePreserving (field U u) μ.toMeasure ρ.toMeasure)
    (M : ℝ) (w : Weight I) :
    pairing ρ U.layout M w = ordinaryWeight μ M w U u := by
  let R := root ρ U.layout M w
  have hm : Measurable R := measurable_root _ _ _ _
  have he := integral_of_preserving h
    (F := fun x => (R x - ∫ y, R y ∂ρ.toMeasure) * outside x)
    ((hm.sub measurable_const).mul measurable_outside)
  refine he.trans ?_
  unfold R
  rw [integral_of_preserving h (measurable_root _ _ _ _)]
  simp only [ordinaryWeight,root_field h,outside_field]

theorem spin_shift (v : Site) (σ : SpinConfiguration 2) :
    shiftSpin (-v) (shiftSpin v σ) = σ := by
  funext y
  simp only [shiftSpin,← add_assoc,add_neg_cancel,zero_add]

theorem read_spin (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (σ : SpinConfiguration 2) :
    read ρ id n i b (spin T z e u v σ) =
      meanMixed ν T.signal T.velocity n i b (fun k => T.signal k (shiftSpin v σ)) := by
  have he := (spin_match hν h).mean_eq n i b (shiftSpin v σ)
  simp only [Function.comp_apply,spin_shift] at he
  exact he

omit [Fintype I] in
theorem field_trim {D : Table J} (f : J → I)
    (h : MeasurePreserving (field U u) μ.toMeasure ρ.toMeasure)
    (hs : ∀ i j, D.S (i,j) = U.S (f i,j))
    (hv : ∀ i b j, D.V i b j = U.V (f i) b j)
    (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) (ω : Field 2) :
    read ρ f n i b (field U u ω) = D.read μ n i b ω := by
  have hi : Match μ ρ (field U u) D.S D.V
      (fun k : J × Fin 2 => signal (f k.1,k.2)) (fun i => velocity (f i)) :=
    ⟨h,fun _ => measurable_pi_apply _,fun _ _ _ => measurable_pi_apply _,
      fun k x => congrFun (hs k.1 k.2).symm x,
      fun j a l x => congrFun (hv j a l).symm x⟩
  exact hi.mean_eq n i b ω

omit [Fintype I] in
theorem spin_trim {D : Grid.Table J} {L : ℝ} {f : J ↪ I}
    (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (ht : Root.Trim T D f L)
    (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) (σ : SpinConfiguration 2) :
    read ρ f n i b (spin T z e u v σ) =
      meanMixed ν D.signal D.velocity n i b (fun k => D.signal k (shiftSpin v σ)) := by
  have hb := spin_match hν h
  have hi : Match ν ρ (spin T z e u v ∘ shiftSpin (-v)) D.signal D.velocity
      (fun k : J × Fin 2 => signal (f k.1,k.2)) (fun i => velocity (f i)) :=
    ⟨hb.preserving,fun _ => measurable_pi_apply _,fun _ _ _ => measurable_pi_apply _,
      fun k x => (hb.match_signal _ _).trans (congrFun (ht.signal k.1 k.2).symm x),
      fun j a l x => (hb.match_velocity _ _ _ _).trans (congrFun (ht.velocity j a l).symm x)⟩
  have he := hi.mean_eq n i b (shiftSpin v σ)
  simp only [Function.comp_apply,spin_shift] at he
  exact he

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
