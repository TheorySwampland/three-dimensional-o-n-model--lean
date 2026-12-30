module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double
import Mathlib.Tactic.Ring

/-! The free chart factor of a finite XY graph is independent of its edge orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open MeasureTheory StatisticalMechanics PhaseDiagram
open Planar.Recovery.Plane.Pressure.Thermal (Network Chart bondStart bondStop)
open Planar.Recovery.Plane.Pressure (center wall_uniform wall_disjoint restrict_integral increase attach)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono internalLift)

variable (β : Length.Band)
open LayerBridge.Twist (graphWeight continuous_graphWeight)
open scoped Classical

section
variable {V E : Type} (G : Network V E)

def coupling [DecidableEq E] (A : Finset E) (e : E) : ℝ :=
  if e ∈ A then (β : ℝ) else 0

variable [Fintype V] [Fintype E] [DecidableEq E]

def weight (A : Finset E) : (V → Circle) → ℝ :=
  graphWeight G.start G.stop (coupling β A)

def partition (A : Finset E) : ℝ :=
  ∫ z, weight β G A z ∂XY.product V

def value (A : Finset E) : ℝ :=
  Real.log (partition β G A)

omit [Fintype V] in
theorem continuous_weight (A : Finset E) : Continuous (weight β G A) :=
  continuous_graphWeight _ _ _

theorem partition_pos (A : Finset E) : 0 < partition β G A := by
  have h : Integrable (weight β G A) (XY.product V) :=
    (continuous_weight β G A).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_exp_pos h

omit [Fintype V] in
theorem weight_sum (A : Finset E) (z : V → Circle) :
    weight β G A z = Real.exp (∑ e ∈ A, (β : ℝ) * XY.re (z (G.start e) / z (G.stop e))) := by
  unfold weight graphWeight
  congr 1
  simp only [coupling, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

end

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} {n : ℕ} (c : Chart G n)

omit [Fintype V] in
theorem inner_weight (o : ↥(box n)) (A : Finset E) (z : V → Circle) :
    weight β G (A ∩ c.support) z =
      Tube.weight (β : ℝ) o (c.retained A) (z ∘ c.vertex) := by
  let H : Network (↥(box n)) (↥(incidentBonds (box n))) := ⟨first o,last o⟩
  let S := Finset.univ.filter (fun b : ↥(internalBonds (box n)) => c.edge b ∈ A)
  let k : ↥(internalBonds (box n)) ↪ ↥(incidentBonds (box n)) :=
    internalLift (Finset.Subset.refl _)
  let R := Finset.univ.filter (fun e : ↥(incidentBonds (box n)) => e.val ∈ c.retained A)
  have ht : Tube.weight (β : ℝ) o (c.retained A) = weight β H R := by
    unfold Tube.weight weight
    congr 1
    funext e
    simp [coupling, Tube.coupling, R]
  have he : A ∩ c.support = S.map c.edge := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hs⟩ := Finset.mem_inter.mp he
      obtain ⟨b,rfl⟩ := (c.mem_support e).mp hs
      simpa [S]
    · intro he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2,
        (c.mem_support (c.edge b)).mpr ⟨b,rfl⟩⟩
  have hk : R = S.map k := by
    ext e
    constructor
    · intro he
      have he' : e.val ∈ c.retained A := (Finset.mem_filter.mp he).2
      let b : ↥(internalBonds (box n)) := ⟨e.val,c.retained_subset A he'⟩
      have hb : c.edge b ∈ A := (c.mem_retained A b).mp he'
      exact Finset.mem_map.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,Subtype.ext rfl⟩
    · intro he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (c.mem_retained A b).mpr (Finset.mem_filter.mp hb).2⟩
  rw [ht, weight_sum β G, weight_sum β H]
  simp only [he, hk, Finset.sum_map]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun b _ => ?_
  have hf : H.start (k b) = bondStart (Ω := box n) b :=
    dite_eq_left (mem_internal.mp b.property).1
  have hl : H.stop (k b) = bondStop (Ω := box n) b :=
    dite_eq_left (mem_internal.mp b.property).2
  rw [hf,hl]
  rcases c.ends b with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · rw [hs,ht]
    rfl
  · rw [hs,ht]
    simp only [Function.comp_apply, XY.real_div]
    ring

theorem inner_total (o : ↥(box n)) (A : Finset E) :
    partition β G (A ∩ c.support) = Strip.Pressure.total β o (c.retained A) := by
  unfold partition
  calc
    _ = ∫ z, Tube.weight (β : ℝ) o (c.retained A) (z ∘ c.vertex) ∂XY.product V :=
      integral_congr_ae (Filter.Eventually.of_forall (inner_weight β c o A))
    _ = _ := restrict_integral c.vertex.injective (LayerBridge.Twist.continuous_graphWeight _ _ _)

omit [Fintype V] in
theorem split_weight (o : ↥(box n)) (A : Finset E) (z : V → Circle) :
    weight β G (A \ c.support) z * Tube.weight (β : ℝ) o (c.retained A) (z ∘ c.vertex) =
      weight β G A z := by
  have hd : Disjoint (A \ c.support) (A ∩ c.support) :=
    Finset.disjoint_left.mpr fun _ he hi => (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp hi).2
  have hu : A \ c.support ∪ (A ∩ c.support) = A := by
    ext e
    simp
  rw [← inner_weight β c o A z, weight_sum β G, weight_sum β G, weight_sum β G,
    ← Real.exp_add, ← Finset.sum_union hd, hu]

variable [DecidableEq V]

theorem exterior_depends {A : Finset E} (hA : c.Sealed A)
    (z w : V → Circle) (h : ∀ i ∈ c.outside, z i = w i) :
    weight β G (A \ c.support) z = weight β G (A \ c.support) w := by
  rw [weight_sum β G, weight_sum β G]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hs,ht⟩ := hA e he
  rw [h _ hs, h _ ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
