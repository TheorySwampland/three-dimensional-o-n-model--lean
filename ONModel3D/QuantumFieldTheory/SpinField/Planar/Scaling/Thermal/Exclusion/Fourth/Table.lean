module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

/-! A finite bond table on the retained graph. Each linked table
determines the labels used for the real-colour comparison, including
when a site is shared between the two colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Stress.Fixed.Gap Delete
open XY.Current (internalBonds)
open Colour (Leg Placement Linked)

abbrev Edge (Λ : Finset Site) := ↥(internalBonds Λ)
abbrev Table (Λ : Finset Site) := Bit (Edge Λ) → Bool

def table (Λ : Finset Site) (ω : Bond.Sample) : Table Λ := fun e => ω.2 e.2 e.1.val

theorem measurable_table (Λ : Finset Site) : Measurable (table Λ) :=
  Measurable.of_eval fun e =>
    (measurable_pi_apply e.1.val).comp ((measurable_pi_apply e.2).comp measurable_snd)

variable {Λ : Finset Site} {t : ℝ} {n : ℕ}

def arm (w : Table Λ) : Arm.BondState Λ := fun c e => w (e,c)

def cluster (w : Table Λ) : Colour.Cluster :=
  fun c x => (Quotient.mk (Bond.component (arm w) c) x).out

theorem cluster_eq {w : Table Λ} {c : Fin 2} {x y : Site} :
    cluster w c x = cluster w c y ↔ Arm.connected (arm w) c x y :=
  Quotient.out_inj.trans Quotient.eq

theorem table_eq (w : Table Λ) :
    table Λ ⁻¹' {w} = Bond.restrict Λ ⁻¹' {arm w} := by
  ext ω
  change table Λ ω = w ↔ Bond.restrict Λ ω = arm w
  constructor
  · intro h
    exact congrArg arm h
  · intro h
    funext e
    exact congrFun (congrFun h e.2) e.1

open Classical in
def family (Λ : Finset Site) (p : Placement t n) (q : Placement 1 n) : Finset (Table Λ) :=
  Finset.univ.filter fun w => Linked (cluster w) p q

@[simp] theorem mem_family {p : Placement t n} {q : Placement 1 n} {w : Table Λ} :
    w ∈ family Λ p q ↔ Linked (cluster w) p q := by
  simp [family]

theorem linked_measurable (Λ : Finset Site) (p : Placement t n) (q : Placement 1 n) :
    MeasurableSet {ω | Linked (Bond.labels Λ ω) p q} := by
  have he : {ω | Linked (Bond.labels Λ ω) p q} =
      table Λ ⁻¹' (family Λ p q : Set (Table Λ)) := by
    ext ω
    exact (mem_family (w := table Λ ω)).symm
  rw [he]
  exact measurable_table Λ (Finset.measurableSet _)

/- Assign a marker to each component that sees an inner endpoint. -/
open Classical in
private def mark (p : Placement t n) (c : Colour.Cluster) (i : Fin 2) (y : Site) : Option Leg :=
  if h : ∃ k : Leg, k.1 = i ∧ c i (p k) = y then some h.choose else none

private theorem mark_eq {p : Placement t n} {q : Placement 1 n} {c : Colour.Cluster}
    (h : Linked c p q) (k : Leg) : mark p c k.1 (c k.1 (p k)) = some k := by
  obtain ⟨j,b⟩ := k
  have he : ∃ k : Leg, k.1 = j ∧ c j (p k) = c j (p (j,b)) := ⟨(j,b),rfl,rfl⟩
  change mark p c j _ = _
  rw [mark, dite_eq_left he]
  apply congrArg some
  suffices ∀ l : Leg, l.1 = j ∧ c j (p l) = c j (p (j,b)) → l = (j,b) from
    this _ he.choose_spec
  rintro ⟨i,a⟩ ⟨hi,hp⟩
  change i = j at hi
  subst i
  cases a <;> cases b
  · rfl
  · exact (h.2 j hp).elim
  · exact (h.2 j hp.symm).elim
  · rfl

def positions (hs : sites t n ⊆ Λ) (p : Placement t n) : Leg → ↥Λ :=
  fun i => ⟨p i, hs (p i).property⟩

theorem safe (K R : ℕ) {b : ℝ} (hb : 0 ≤ b) (hi : sites t n ⊆ Λ)
    (ho : sites 1 n ⊆ Λ) (p : Placement t n) (q : Placement 1 n) :
    ∀ w ∈ family Λ p q, Safe (Ring.Lattice.graph Λ K R hb) Prod.fst
      (positions hi p) (positions ho q) w := by
  intro w hw
  have hl := mem_family.mp hw
  refine ⟨fun i x => mark p (cluster w) i (cluster w i x.val), ?_, ?_⟩
  · intro k
    change mark p (cluster w) k.1 (cluster w k.1 (p k)) = some k ∧
      mark p (cluster w) k.1 (cluster w k.1 (q k)) = some k
    rw [← hl.1 k]
    exact ⟨mark_eq hl k,mark_eq hl k⟩
  · intro e c he
    refine congrArg (mark p (cluster w) c) (cluster_eq.mpr ?_)
    exact Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
