module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube

/-!
# Observed bonds of a punctured cube

Both free laws are embedded in the larger volume. The observed edges
are exactly the bonds internal to the observation window. Every
remaining bond that meets this window does so on its outer wall,
since the inner hole has already been deleted.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction Construction.WallGate StatisticalMechanics
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge.Twist
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds internal_subset mem_internal)
open NonGaussian

variable {A D Ω : Finset Site} (o : ↥Ω) {β : ℝ} {s L n t : ℕ}
  {ω : BondState A} {q : Site → Site} {i : Fin 2}

theorem index_val {x : Site} (h : x ∈ Ω) : (WallGate.index o x).val = x := by
  simp [WallGate.index, h]

def lift (q : Site → Site) (i : ↥Ω) : ↥Ω := WallGate.index o (q i.val)

theorem lift_index (q : Site → Site) {x : Site} (hx : x ∈ Ω) :
    lift o q (WallGate.index o x) = WallGate.index o (q x) := by rw [lift, index_val o hx]

theorem Representatives.maps (h : Representatives ω i s L q) (hw : cubeWall L ⊆ A)
    (ha : A ⊆ Ω) (j : ↥Ω) (_hj : j ∈ region Ω A) : lift o q j ∈ region Ω A := by
  rw [mem_region, lift, index_val o (ha (hw (h.boundary _)))]
  exact hw (h.boundary _)

theorem inside_freeCoupling (ha : A ⊆ D) (hd : D ⊆ Ω) :
    inside (region Ω A) (first o) (last o) (XY.freeCoupling β D Ω) = XY.freeCoupling β A Ω := by
  funext e
  by_cases he : e.val.1 ∈ D ∧ target e.val ∈ D
  · simp only [inside, first, last, mem_region, index_val o (hd he.1), index_val o (hd he.2),
      XY.freeCoupling, ite_eq_left he]
  · have h : ¬ (e.val.1 ∈ A ∧ target e.val ∈ A) := fun h => he ⟨ha h.1, ha h.2⟩
    simp [inside, XY.freeCoupling, he, h]

/-- Both endpoints of each actual edge are read from the ambient angles. -/
theorem inside_product (ha : A ⊆ D) (hd : D ⊆ Ω) (a : ↥Ω → Circle) :
    graphWeight (first o) (last o)
        (inside (region Ω A) (first o) (last o) (XY.freeCoupling β D Ω)) a =
      ∏ e : ↥(internalBonds A), Real.exp (β * XY.re
        (a (WallGate.index o e.val.1) / a (WallGate.index o (target e.val)))) := by
  let f (e : LatticeBond) := β * XY.re
    (a (WallGate.index o e.1) / a (WallGate.index o (target e)))
  have hs : internalBonds A ⊆ incidentBonds Ω := internal_subset.trans (incident_mono (ha.trans hd))
  have he : (incidentBonds Ω).filter (fun e => e ∈ internalBonds A) = internalBonds A := by
    ext e
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  rw [inside_freeCoupling o ha hd, graphWeight, ← Real.exp_sum]
  apply congrArg Real.exp
  calc
    _ = ∑ e ∈ incidentBonds Ω, if e ∈ internalBonds A then f e else 0 := by
      rw [← Finset.sum_coe_sort (incidentBonds Ω)]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [XY.freeCoupling, mem_internal, ite_mul, zero_mul, f, first, last]
    _ = _ := by rw [← Finset.sum_filter, he, ← Finset.sum_coe_sort (internalBonds A)]

theorem window_boundary (hL : 0 < L) (hn : 4 * L ≤ n) (o : ↥(window t n)) :
    Boundary (region (window t n) (window t L)) (first o) (last o)
      (XY.freeCoupling betaChi (window t (4*L)) (window t n)) (region (window t n) (cubeWall L)) := by
  intro e he hc
  have hd : e.val.1 ∈ window t (4*L) ∧ target e.val ∈ window t (4*L) :=
    of_not_not fun h => he (ite_eq_right h)
  have hx := window_mono t hn hd.1
  have hy := window_mono t hn hd.2
  simp only [mem_region, first, last, index_val o hx, index_val o hy] at hc ⊢
  constructor
  · intro h
    by_contra hg
    have hi : e.val ∈ incidentBonds (box L \ cubeWall L) := mem_incident.mpr
      (Or.inl (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hg⟩))
    exact hc ⟨h, Finset.mem_sdiff.mpr ⟨cube_inside hL (endpoints_mem hi).2,
      (Finset.mem_sdiff.mp hd.2).2⟩⟩
  · intro h
    by_contra hg
    have hi : e.val ∈ incidentBonds (box L \ cubeWall L) := mem_incident.mpr
      (Or.inr (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hg⟩))
    exact hc ⟨Finset.mem_sdiff.mpr ⟨cube_inside hL (endpoints_mem hi).1,
      (Finset.mem_sdiff.mp hd.1).2⟩, h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
