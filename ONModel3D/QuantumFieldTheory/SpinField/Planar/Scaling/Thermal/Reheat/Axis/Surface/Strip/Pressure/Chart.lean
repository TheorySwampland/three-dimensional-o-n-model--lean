module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Lattice

/-! The periodic and free partition functions in a finite chart at a fixed band temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open Length (Band)
open LayerBridge.Twist (graphWeight continuous_graphWeight)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_subset)
open Planar.Recovery.Plane.Pressure (tip place chart slot support retained patch center
  tip_slot chart_injective)

variable (β : Band) {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- Keep precisely the bonds whose starting sites belong to the selected region. -/
def bond (A : Finset T) (e : T × Fin 3) : ℝ := if e.1 ∈ A then (β : ℝ) else 0

/-- The XY partition function of a selected bond region on the torus. -/
def partition (p : Site →+ T) (A : Finset T) : ℝ :=
  ∫ z, graphWeight Prod.fst (tip p) (bond β A) z ∂XY.product T

theorem partition_empty (p : Site →+ T) : partition β p ∅ = 1 := by
  simp [partition,graphWeight,bond]

theorem partition_pos (p : Site →+ T) (A : Finset T) : 0 < partition β p A := by
  have hc := continuous_graphWeight Prod.fst (tip p) (bond β A)
  have h : Integrable (graphWeight Prod.fst (tip p) (bond β A)) (XY.product T) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_exp_pos h

open scoped InnerProductSpace in
theorem partition_full (p : Site →+ T) :
    partition β p Finset.univ = torusPartition 2 (β : ℝ) p := by
  unfold partition torusPartition
  rw [← (XY.points_preserving T).integral_comp (XY.points T).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with η
  have hp (i : T) : XY.points T η i = XY.point (η i) := rfl
  simp only [graphWeight,torusWeight,torusEnergy,bond,Finset.mem_univ,ite_true,
    Fintype.sum_prod_type,tip,hp,← XY.inner_eq,Finset.mul_sum]

def innerBond (p : Site →+ T) (c : T) (Ω : Finset Site) (A : Finset T) (e : T × Fin 3) : ℝ :=
  if e ∈ support p c Ω then bond β A e else 0

def outerBond (p : Site →+ T) (c : T) (Ω : Finset Site) (A : Finset T) (e : T × Fin 3) : ℝ :=
  if e ∈ support p c Ω then 0 else bond β A e

def total {Ω : Finset Site} (o : ↥Ω) (E : Finset LatticeBond) : ℝ :=
  ∫ z, Tube.weight (β : ℝ) o E z ∂XY.product ↥Ω

theorem total_pos {Ω : Finset Site} (o : ↥Ω) (E : Finset LatticeBond) : 0 < total β o E :=
  LayerBridge.Twist.total_pos (continuous_graphWeight _ _ _) (fun _ => Real.exp_pos _)

def value (p : Site →+ T) (A : Finset T) : ℝ := Real.log (partition β p A)

def price (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) : ℝ :=
  Real.log (total β (center r) (retained p c (box (4*r)) A))

def change (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) : ℝ :=
  price β p c r (A ∪ patch p c r) - price β p c r A

def Comparisons (K : ℝ) : Prop :=
  ∀ {B : Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (p : Site →+ B) (c : B) (r : ℕ) (A : Finset B), 1 ≤ r →
    Set.InjOn p (↑(box (5*r)) : Set Site) →
    change β p c r A ≤ value β p (A ∪ patch p c r) - value β p A ∧
    value β p (A ∪ patch p c r) - value β p A ≤ change β p c r A + K

/-- The periodic weight of the bonds retained by an injective chart is the
finite lattice weight evaluated on the same site values. -/
theorem inner_weight {p : Site →+ T} {Ω : Finset Site} (c : T) (o : ↥Ω)
    (hp : Set.InjOn p (Ω : Set Site)) (A : Finset T) (z : T → Circle) :
    graphWeight Prod.fst (tip p) (innerBond β p c Ω A) z =
      Tube.weight (β : ℝ) o (retained p c Ω A) (z ∘ chart p c Ω) := by
  let E := retained p c Ω A
  let F (e : LatticeBond) := (β : ℝ) * XY.re (z (place p c e.1) / z (place p c (target e)))
  let G (e : T × Fin 3) := innerBond β p c Ω A e * XY.re (z e.1 / z (tip p e))
  have hE (e : LatticeBond) (he : e ∈ E) :
      e ∈ internalBonds Ω ∧ place p c e.1 ∈ A := Finset.mem_filter.mp he
  have hinj : Set.InjOn (slot p c) (E : Set LatticeBond) := by
    intro e he f hf h
    have hx : p e.1 = p f.1 := add_left_cancel (congrArg Prod.fst h)
    exact Prod.ext (hp (mem_internal.mp (hE e he).1).1 (mem_internal.mp (hE f hf).1).1 hx)
      (congrArg (fun e : T × Fin 3 => e.2) h)
  have hzero (e : T × Fin 3) (he : e ∉ E.image (slot p c)) : G e = 0 := by
    by_cases hs : e ∈ support p c Ω
    · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
      have hn : place p c f.1 ∉ A := fun ha =>
        he (Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,ha⟩,rfl⟩)
      have hb : bond β A (slot p c f) = 0 := ite_eq_right hn
      dsimp only [G]
      rw [innerBond,ite_eq_left hs,hb,zero_mul]
    · simp only [G,innerBond,ite_eq_right hs,zero_mul]
  have hleft : (∑ e, G e) = ∑ e ∈ E, F e := by
    rw [← Finset.sum_subset (Finset.subset_univ (E.image (slot p c)))
      (fun e _ he => hzero e he),Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun e he => ?_
    have hs : slot p c e ∈ support p c Ω := Finset.mem_image.mpr ⟨e,(hE e he).1,rfl⟩
    have hb : bond β A (slot p c e) = (β : ℝ) := ite_eq_left (hE e he).2
    dsimp only [G]
    rw [innerBond,ite_eq_left hs,hb,tip_slot]; rfl
  have hsub : E ⊆ incidentBonds Ω := fun e he => internal_subset (hE e he).1
  have hright : (∑ e : ↥(incidentBonds Ω), Tube.coupling (β : ℝ) Ω E e *
      XY.re ((z ∘ chart p c Ω) (first o e) / (z ∘ chart p c Ω) (last o e))) =
      ∑ e ∈ E, F e := by
    calc
      _ = ∑ e : ↥(incidentBonds Ω), if e.val ∈ E then F e.val else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e.val ∈ E
        · obtain ⟨ha,hb⟩ := mem_internal.mp (hE e.val he).1
          simp only [Tube.coupling,ite_eq_left he,first,last,index,dite_eq_left ha,
            dite_eq_left hb,Function.comp_apply,chart,F]
        · simp only [Tube.coupling,ite_eq_right he,zero_mul]
      _ = ∑ e ∈ (incidentBonds Ω).filter (fun e => e ∈ E), F e := by
        rw [Finset.sum_coe_sort (incidentBonds Ω)
          (fun e : LatticeBond => if e ∈ E then F e else 0),Finset.sum_filter]
      _ = _ := by
        congr 1
        ext e
        rw [Finset.mem_filter]
        exact ⟨And.right,fun he => ⟨hsub he,he⟩⟩
  exact congrArg Real.exp (hleft.trans hright.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure
end
