module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table

/-! Joint Borel measurability of continuum tables, including the true
posterior, the noise average and the positional cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

variable {I A : Type} [MeasurableSpace A] {M : ℝ} {D : A → Table I}

structure MeasurablePlan (M : ℝ) (D : A → Table I) : Prop where
  pos : ∀ i, Measurable fun a => (D a).pos i
  cutoff : ∀ n (i : Fin n → I), MeasurableSet {a | Grid.Included (D a).layout M n i}
  signal : ∀ u, Measurable fun p : A × Field 2 => (D p.1).S u p.2
  velocity : ∀ i b j, Measurable fun p : A × Field 2 => (D p.1).V i b j p.2

def MeasurableWeight (w : A → Weight I) : Prop :=
  ∀ n i b, Measurable (fun a => w a n i b)

theorem MeasurablePlan.comp {A' : Type} [MeasurableSpace A'] {g : A' → A}
    (h : MeasurablePlan M D) (hg : Measurable g) : MeasurablePlan M (D ∘ g) where
  pos i := (h.pos i).comp hg
  cutoff n i := (h.cutoff n i).preimage hg
  signal u := (h.signal u).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  velocity i b j := (h.velocity i b j).comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem measurable_eval [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A]
    [SecondCountableTopology A] [OpensMeasurableSpace A] {f : A → SpinTest 2}
    (hf : Continuous f) : Measurable fun p : A × Field 2 => p.2 (f p.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun a (ω : Field 2) => ω (f a))
    (fun ω => ω.continuous.comp hf) (fun a => (continuous_eval_const (f a)).measurable)

variable [Fintype I] {w : A → Weight I}

theorem MeasurablePlan.read (h : MeasurablePlan M D) (μ : FieldLaw 2)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Measurable fun p : A × Field 2 => (D p.1).read μ n i b p.2 := by
  let U := (A × Field 2) × (I × Fin 2 → ℝ)
  let g : U → A := fun p => p.1.1
  let y : U → I × Fin 2 → ℝ := fun p => (D (g p)).report p.1.2 p.2
  have hy (u) : Measurable fun p => y p u :=
    ((h.signal u).comp measurable_fst).add ((measurable_pi_apply u).comp measurable_snd)
  have hd : MeasurablePlan M (D ∘ g) := h.comp (measurable_fst.comp measurable_fst)
  have hm := measurable_mixed_with μ (S := fun p => (D (g p)).S)
    (V := fun p => (D (g p)).V) (y := y) hd.signal hd.velocity hy n i b
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := Grid.noise I)).measurable

theorem MeasurablePlan.layer (h : MeasurablePlan M D) (hw : MeasurableWeight w)
    (μ : FieldLaw 2) (n : ℕ) :
    Measurable fun p : A × Field 2 => (D p.1).layer μ M (w p.1) n p.2 := by
  classical
  unfold Table.layer
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => ?_)
  refine Measurable.ite ((h.cutoff n i).preimage measurable_fst) ?_ measurable_const
  exact Finset.measurable_fun_sum _ fun b _ => ((hw n i b).comp measurable_fst).mul
    (h.read μ n i b)

theorem MeasurablePlan.rootRead (h : MeasurablePlan M D) (hw : MeasurableWeight w)
    (μ : FieldLaw 2) :
    Measurable fun p : A × Field 2 => (D p.1).rootRead μ M (w p.1) p.2 :=
  (h.layer hw μ 2).add (h.layer hw μ 3)

theorem MeasurablePlan.centered (h : MeasurablePlan M D) (hw : MeasurableWeight w)
    (μ : FieldLaw 2) :
    Measurable fun p : A × Field 2 => (D p.1).rootRead μ M (w p.1) p.2 -
      ∫ ω, (D p.1).rootRead μ M (w p.1) ω ∂μ.toMeasure := by
  have hm := h.rootRead hw μ
  exact hm.sub ((hm.stronglyMeasurable.integral_prod_right'
    (ν := μ.toMeasure)).measurable.comp measurable_fst)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
