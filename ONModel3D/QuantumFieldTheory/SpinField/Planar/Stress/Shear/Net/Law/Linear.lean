module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Linear

/-! Exact linearity in the deterministic weights, retained after
centering and the public design integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

variable {I A : Type} [Fintype I] [MeasurableSpace A]
    {μ : FieldLaw 2} {D : A → Table I} {x : Point 2} {r c B M L L' : ℝ}
    {w v : A → Weight I}

theorem Table.layer_add (T : Table I) (μ : FieldLaw 2) (M : ℝ) (w v : Weight I)
    (n : ℕ) (ω : Field 2) :
    T.layer μ M (w + v) n ω = T.layer μ M w n ω + T.layer μ M v n ω := by
  classical
  rw [layer, layer, layer, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  split <;> simp [add_mul, Finset.sum_add_distrib]

theorem Table.rootRead_add (T : Table I) (μ : FieldLaw 2) (M : ℝ) (w v : Weight I)
    (ω : Field 2) :
    T.rootRead μ M (w + v) ω = T.rootRead μ M w ω + T.rootRead μ M v ω := by
  simp only [rootRead,layer_add]
  ring

theorem reading_add {T : Table I} {w v : Weight I}
    (hw : MemLp (T.rootRead μ M w) 2 μ.toMeasure)
    (hv : MemLp (T.rootRead μ M v) 2 μ.toMeasure) :
    reading μ T M (w + v) = reading μ T M w + reading μ T M v := by
  have he : lift μ (T.rootRead μ M (w+v)) =
      lift μ (T.rootRead μ M w) + lift μ (T.rootRead μ M v) := by
    rw [lift_eq hw.coeFn_toLp, lift_eq hv.coeFn_toLp]
    apply lift_eq
    filter_upwards [hw.coeFn_toLp,hv.coeFn_toLp,Lp.coeFn_add (hw.toLp _) (hv.toLp _)]
      with ω hω hω' hs
    rw [hs,Pi.add_apply,hω,hω',Table.rootRead_add]
  simp only [reading,center,he,inner_add_right,add_smul]
  abel

theorem ValidPlan.add (h : ValidPlan μ D x r c B M L w)
    (h' : ValidPlan μ D x r c B M L' v) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) :
    plan μ P D M t (w + v) = plan μ P D M t w + plan μ P D M t v := by
  have he (a) : reading μ (D a) M ((w+v) a) =
      reading μ (D a) M (w a) + reading μ (D a) M (v a) :=
    reading_add (h.realizes hm a).memLp (h'.realizes hm a).memLp
  unfold plan
  simp_rw [he]
  rw [integral_add (h.average_bound hm P).1 (h'.average_bound hm P).1, smul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
