module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Read
import Mathlib.Tactic.Ring

/-! Sum the two-color marginal over an arbitrary allowed set per edge.
This is the signed spin representation of the seven classes in
scalar-phase/finite.md, lines 13–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

abbrev Flag := Digit × Digit
abbrev Double := Spins × Spins

def ticket (e : LatticeBond) (ω : Net) : Flag := (ω.1 e,ω.2 e)

def boxEvent (S : Finset LatticeBond) (A : LatticeBond → Finset Flag) : Set Net :=
  {ω | ∀ e ∈ S, ticket e ω ∈ A e}

theorem boxEvent_eq (S : Finset LatticeBond) (A : LatticeBond → Finset Flag) :
    boxEvent S A =
      record S ⁻¹' ↑(Fintype.piFinset (fun e : ↥S => A e.val)) := by
  ext ω
  rw [Set.mem_preimage,Finset.mem_coe,Fintype.mem_piFinset]
  exact ⟨fun h e => h e.val e.property,fun h e he => h ⟨e,he⟩⟩

def stage (β : ℝ) : Measure Double := (plus β).toMeasure.prod (free β).toMeasure

instance stageProbability (β : ℝ) : IsProbabilityMeasure (stage β) := by
  unfold stage
  infer_instance

def pairSource (x y : Site) (w : Double) := pair x y w.1 * pair x y w.2

def entry (β : ℝ) (e : LatticeBond) (a : Flag) (w : Double) :=
  factor β e a.1 w.1 * factor β e a.2 w.2

def total (β : ℝ) (e : LatticeBond) (D : Finset Flag) (w : Double) :=
  ∑ a ∈ D, entry β e a w

variable {β : ℝ}

theorem mass_record (hb : 0 < β) (x y : Site) (S : Finset LatticeBond)
    (a : Record S) : (joint hb x y).real (record S ⁻¹' {a}) =
      ∫ w, pairSource x y w * ∏ e : ↥S, entry β e.val (a e) w ∂stage β := by
  rw [record_eq, joint_rect,source_cylinder,source_cylinder,readings,readings]
  change (∫ σ, (pair x y * table β S (Prod.fst ∘ a)) σ ∂(plus β).toMeasure) *
      (∫ τ, (pair x y * table β S (Prod.snd ∘ a)) τ ∂(free β).toMeasure) = _
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [ContinuousMap.mul_apply,table_apply,entry,Finset.prod_mul_distrib,
    Function.comp_apply,pairSource]
  ring

theorem mass_event (hb : 0 < β) (x y : Site) (S : Finset LatticeBond)
    (A : LatticeBond → Finset Flag) :
    (joint hb x y).real (boxEvent S A) =
      ∫ w, pairSource x y w * ∏ e ∈ S, total β e (A e) w ∂stage β := by
  let K := Fintype.piFinset (fun e : ↥S => A e.val)
  have h (w : Double) :
      (∏ e ∈ S, total β e (A e) w) =
        ∑ a ∈ K, ∏ e : ↥S, entry β e.val (a e) w := by
    rw [← Finset.prod_finset_coe (fun e => total β e (A e) w)]
    exact Finset.prod_univ_sum (fun e : ↥S => A e.val)
      (fun e a => entry β e.val a w)
  have hi (a : Record S) : Integrable
      (fun w => pairSource x y w * ∏ e : ↥S, entry β e.val (a e) w) (stage β) := by
    have hc : Continuous (fun w => pairSource x y w * ∏ e : ↥S, entry β e.val (a e) w) := by
      unfold pairSource entry
      fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [boxEvent_eq,← sum_measureReal_preimage_singleton K
    (fun a _ => record_measurable S (measurableSet_singleton a))]
  simp_rw [h,Finset.mul_sum]
  rw [integral_finsetSum K (fun a _ => hi a)]
  exact Finset.sum_congr rfl fun a _ => mass_record hb x y S a

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
