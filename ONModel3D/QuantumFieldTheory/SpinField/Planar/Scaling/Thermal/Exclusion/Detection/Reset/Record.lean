module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Record

/-! Replace every rim-connected sign in one chosen coordinate by a
fixed sign. The resulting detector, restricted to two active labels,
reads only the uncoloured record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Reset

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample rim signed record labels label_eq restrict)
open Colour (Leg)
open Wall (Detector)
open XY.Current (internalBonds mem_internal)
open Stress.Fixed.Gap.Arm (BondState connected)
open Stress.Fixed.Gap.Arm.Band (refl symm trans)
open scoped Classical Topology

variable {A Λ : Finset Site} {w : BondState A} {ω : Sample} {σ : SpinConfiguration 2}
  {x y z : Site} {k : Leg} {i : Fin 2} {t : ℝ} {n : ℕ}

/-- A component reaches the rim using only edges in the recorded set. -/
def Hit (w : BondState A) (i : Fin 2) (x : Site) : Prop :=
  ∃ y ∈ rim A, connected w i x y

theorem Hit.of_connected (h : Hit w i y) (he : connected w i x y) : Hit w i x := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hz,trans he h⟩

/-- The two labels are selected without looking at their signs. -/
def Two (w : BondState A) (i : Fin 2) (t : ℝ) (n : ℕ) : Prop :=
  ∃ x ∈ sites t n, ∃ y ∈ sites t n, Hit w i x ∧ Hit w i y ∧
    ∀ z ∈ sites t n, Hit w i z → connected w i z x ∨ connected w i z y

def force (w : BondState A) (k : Leg) (σ : SpinConfiguration 2) (x : Site) (j : Fin 2) : ℝ :=
  if j = k.1 ∧ Hit w k.1 x then
    if k.2 then -|(σ x).val j| else |(σ x).val j|
  else (σ x).val j

def score (D : Detector) (k : Leg) (t : ℝ) (n : ℕ) (w : BondState A)
    (σ : SpinConfiguration 2) : ℝ :=
  D.score fun j => ∑ x : ↥(sites t n),
    D.window j x * force w k σ x (D.colour j) / unit t n

theorem continuous_score (D : Detector) (k : Leg) (t : ℝ) (n : ℕ) (w : BondState A) :
    Continuous (score D k t n w) := by
  have hl : LipschitzWith ⟨D.L, D.lip_pos.le⟩ D.score :=
    LipschitzWith.of_dist_le_mul fun s u => by
      rw [Real.dist_eq, dist_eq_norm]
      exact D.lip s u
  refine hl.continuous.comp (continuous_pi fun j => ?_)
  refine continuous_finsetSum _ fun x _ => ?_
  dsimp only [force]
  split
  · split <;> fun_prop
  · fun_prop

theorem score_eq {τ : SpinConfiguration 2}
    (h : ∀ x ∈ sites t n, ∀ j, force w k σ x j = (τ x).val j) (D : Detector) :
    score D k t n w σ = D.read t n τ := by
  refine congrArg D.score (funext fun j => Finset.sum_congr rfl fun x _ => ?_)
  rw [h x x.property]

def event (A : Finset Site) (D : Detector) (k : Leg) (t : ℝ) (n : ℕ) : Set Sample :=
  {ω | Two (restrict A ω) k.1 t n ∧ 1 / 3 < score D k t n (restrict A ω) ω.1}

theorem measurable_event (A : Finset Site) (D : Detector) (k : Leg) (t : ℝ) (n : ℕ) :
    MeasurableSet (event A D k t n) := by
  have h : event A D k t n =
      ⋃ w : BondState A, {ω : Sample | restrict A ω = w ∧ Two w k.1 t n ∧
        1 / 3 < score D k t n w ω.1} := by
    ext ω
    simp [event]
  rw [h]
  refine MeasurableSet.iUnion fun w => ?_
  exact (measurableSet_eq_fun (Delete.Bond.measurable_restrict A) measurable_const).inter
    ((MeasurableSet.const _).inter (measurableSet_lt measurable_const
      ((continuous_score D k t n w).measurable.comp measurable_fst)))

theorem uncolored (ha : sites t n ⊆ A) (D : Detector) (k : Leg) :
    Delete.Uncolored A k.1 (event A D k t n) := by
  refine ⟨measurable_event .., ?_⟩
  intro ω ξ hr ho hb hu
  have h (x : Site) (hx : x ∈ A) (j : Fin 2) :
      force (restrict A ω) k ω.1 x j = force (restrict A ω) k ξ.1 x j := by
    by_cases hj : j = k.1
    · subst j
      by_cases hp : Hit (restrict A ω) k.1 x
      · simp [force,hp,hb x hx]
      · simp [force,hp,hu x hx hp]
    · simp [force,hj,ho x hx j hj]
  have he : score D k t n (restrict A ω) ω.1 = score D k t n (restrict A ω) ξ.1 := by
    refine congrArg D.score (funext fun j => Finset.sum_congr rfl fun x _ => ?_)
    rw [h x (ha x.property)]
  simp only [event, Set.mem_ofPred_eq, ← hr, he]

theorem local_event (ha : sites t n ⊆ A) (D : Detector) (k : Leg) :
    Delete.Bond.Local A (event A D k t n) := by
  have h := uncolored ha D k
  refine ⟨h.measurable, ?_⟩
  intro ω ξ hs he
  apply h.agree
  · funext j f
    exact he j f.val (mem_internal.mp f.property).1 (mem_internal.mp f.property).2
  · intro x hx j _
    rw [hs x hx]
  · intro x hx
    rw [hs x hx]
  · intro x hx _
    rw [hs x hx]

end Reset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
