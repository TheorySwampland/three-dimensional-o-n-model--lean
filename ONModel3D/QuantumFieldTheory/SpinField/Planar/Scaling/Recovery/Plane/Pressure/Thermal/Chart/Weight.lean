module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Restriction
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double
import Mathlib.Tactic.Ring

/-! The chart's retained edge list has the free lattice weight, even
when the orientations of the host edges differ from those on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Chart

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internalLift)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} {n : ℕ} (c : Chart G n)

omit [Fintype V] in
theorem inner_weight (o : ↥(box n)) (A : Finset E) (z : V → Circle) :
    G.weight (A ∩ c.support) z =
      Tube.weight betaChi o (c.retained A) (z ∘ c.vertex) := by
  let H : Network (↥(box n)) (↥(incidentBonds (box n))) := ⟨first o,last o⟩
  let S := Finset.univ.filter (fun b : ↥(internalBonds (box n)) => c.edge b ∈ A)
  let k : ↥(internalBonds (box n)) ↪ ↥(incidentBonds (box n)) :=
    internalLift (Finset.Subset.refl _)
  let R := Finset.univ.filter (fun e : ↥(incidentBonds (box n)) => e.val ∈ c.retained A)
  have ht : Tube.weight betaChi o (c.retained A) = H.weight R := by
    unfold Tube.weight Network.weight
    congr 1
    funext e
    simp [Network.coupling, Tube.coupling, R]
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
  rw [ht, G.weight_sum, H.weight_sum]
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
    G.partition (A ∩ c.support) = total o (c.retained A) := by
  unfold Network.partition
  calc
    _ = ∫ z, Tube.weight betaChi o (c.retained A) (z ∘ c.vertex) ∂XY.product V :=
      integral_congr_ae (Filter.Eventually.of_forall (c.inner_weight o A))
    _ = _ := restrict_integral c.vertex.injective (LayerBridge.Twist.continuous_graphWeight _ _ _)

omit [Fintype V] in
theorem split_weight (o : ↥(box n)) (A : Finset E) (z : V → Circle) :
    G.weight (A \ c.support) z * Tube.weight betaChi o (c.retained A) (z ∘ c.vertex) =
      G.weight A z := by
  have hd : Disjoint (A \ c.support) (A ∩ c.support) :=
    Finset.disjoint_left.mpr fun _ he hi => (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp hi).2
  have hu : A \ c.support ∪ (A ∩ c.support) = A := by
    ext e
    simp
  rw [← c.inner_weight o A z, G.weight_sum, G.weight_sum, G.weight_sum,
    ← Real.exp_add, ← Finset.sum_union hd, hu]

variable [DecidableEq V]

theorem exterior_depends {A : Finset E} (hA : c.Sealed A)
    (z w : V → Circle) (h : ∀ i ∈ c.outside, z i = w i) :
    G.weight (A \ c.support) z = G.weight (A \ c.support) w := by
  rw [G.weight_sum, G.weight_sum]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hs,ht⟩ := hA e he
  rw [h _ hs, h _ ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Chart
end
