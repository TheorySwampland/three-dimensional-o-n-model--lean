module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Record

/-! A continuous spin representative of each fixed-table record,
obtained by folding only components which touch the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Arm (BondState connected)
open Bond (Sample)
open scoped Classical Topology
open XY.Current (internalBonds)

variable {A : Finset Site} {w : BondState A} {i : Fin 2} {E : Set Sample}

def touches (w : BondState A) (i : Fin 2) (x : Site) : Prop :=
  ∃ y ∈ Bond.rim A, connected w i x y

def fold (w : BondState A) (i : Fin 2) (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  FixedCenter.Large.Sign.flip i (fun x =>
    if touches w i x ∧ (σ x).val i < 0 then -1 else 1) σ

theorem fold_coord (w : BondState A) (i : Fin 2) (σ : SpinConfiguration 2) (x : Site) (j : Fin 2) :
    (fold w i σ x).val j =
      if j = i ∧ touches w i x then |(σ x).val j| else (σ x).val j := by
  by_cases hj : j = i
  · subst j
    refine (FixedCenter.Large.Sign.flip_hidden (N := 2) (a := i)
      (fun y => if touches w i y ∧ (σ y).val i < 0 then -1 else 1) σ x).trans ?_
    by_cases ht : touches w i x
    · by_cases hn : (σ x).val i < 0
      · simp [ht,hn,abs_of_neg hn,FixedCenter.Large.Sign.unit]
      · simp [ht,hn,abs_of_nonneg (not_lt.mp hn)]
    · simp [ht]
  · rw [ite_eq_right (fun h => hj h.1)]
    exact FixedCenter.Large.Sign.flip_other (N := 2) (a := i) (k := j) _ σ x hj

theorem continuous_fold (w : BondState A) (i : Fin 2) : Continuous (fold w i) := by
  refine continuous_pi fun x => continuous_induced_rng.mpr ?_
  change Continuous (fun σ => (fold w i σ x).val)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (f := fun σ j => (fold w i σ x).val j) (continuous_pi fun j => ?_)
  change Continuous (fun σ => (fold w i σ x).val j)
  by_cases h : j = i ∧ touches w i x
  · rw [show (fun σ => (fold w i σ x).val j) =
      (fun σ : SpinConfiguration 2 => |(σ x).val j|) from
      funext fun σ => (fold_coord w i σ x j).trans (ite_eq_left h)]
    fun_prop
  · rw [show (fun σ => (fold w i σ x).val j) =
      (fun σ : SpinConfiguration 2 => (σ x).val j) from
      funext fun σ => (fold_coord w i σ x j).trans (ite_eq_right h)]
    fun_prop

def extend (w : BondState A) : Bond.Table :=
  fun j f => if hf : f ∈ internalBonds A then w j ⟨f,hf⟩ else false

theorem restrict_extend (w : BondState A) (σ : SpinConfiguration 2) :
    Bond.restrict A (σ,extend w) = w := by
  funext j f
  exact dite_eq_left f.property

def event (w : BondState A) (E : Set Sample) : Set (SpinConfiguration 2) :=
  (fun σ => (σ,extend w)) ⁻¹' E

theorem measurable_event (h : Uncolored A i E) (w : BondState A) :
    MeasurableSet (event w E) :=
  (measurable_id.prodMk measurable_const) h.measurable

theorem event_depends (h : Uncolored A i E) (w : BondState A) :
    DependsOn ((event w E).indicator (fun _ => (1 : ℝ))) (A : Set Site) := by
  intro σ τ he
  have ha : σ ∈ event w E ↔ τ ∈ event w E :=
    h.agree (σ,extend w) (τ,extend w) ((restrict_extend _ _).trans (restrict_extend _ _).symm)
      (fun x hx j _ => congrArg (fun z : Spin 2 => z.val j) (he x hx))
      (fun x hx => congrArg (fun z : Spin 2 => |z.val i|) (he x hx))
      (fun x hx _ => congrArg (fun z : Spin 2 => z.val i) (he x hx))
  exact if_congr ha rfl rfl

theorem mem_event (h : Uncolored A i E) (ω : Sample) :
    ω ∈ E ↔ fold (Bond.restrict A ω) i ω.1 ∈ event (Bond.restrict A ω) E := by
  refine h.agree _ (_, extend _) (restrict_extend _ _).symm ?_ ?_ ?_
  · intro x _ j hj
    simp only [fold_coord, hj, false_and, ite_false]
  · intro x _
    rw [fold_coord]
    split <;> simp
  · intro x _ hn
    simp only [fold_coord, touches, hn, and_false, ite_false]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored
end
