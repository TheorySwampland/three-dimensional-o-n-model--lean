module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall

/-!
# From the rectangular-record estimate to a thin wall displacement
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


namespace Ramp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The exterior of the full strip can be replaced by six faces.
The conditional information on its two ends then costs at most one
fixed-ratio bound per covering rectangle. -/
theorem strip (h : Ramp ν) (hν : IsFreeBoundaryState betaChi ν) : StripBudget ν := by
  let N : ℕ := (2*48+1)^3
  obtain ⟨A, ha, hb⟩ := h (6+N)
  have hn : 0 < N := by unfold N; positivity
  refine ⟨N * A, by positivity, ?_⟩
  obtain ⟨R, hr⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop (8*R)] with r hR
  intro d T hlo _ L
  let V := d.D (L+T)
  let U := d.D (L+L)
  let K := frame (ends d (L+T))
  have hp : d.D L ⊆ U := d.mono (by omega)
  have hu : U ⊆ V := d.mono (by unfold L; omega)
  have hd : Disjoint V (K.biUnion rect) := by
    simpa only [rect_ends] using frame_disjoint (ends d (L+T))
  have hh : neighborhood V ⊆ V ∪ K.biUnion rect := by
    simpa only [rect_ends] using frame_contains (ends d (L+T))
  rw [price_cmi hν hp hu hd hh]
  obtain ⟨I,hi,he,hsep⟩ := strip_cover d T
  have hsize : K.card + I.card ≤ 6 + N := Nat.add_le_add (frame_card _) hi
  have hdis : Disjoint (V \ U) (I.biUnion rect) := by
    rw [he]
    exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (hp hy)
  have he' : I.biUnion rect = d.D L := he
  rw [← he']
  have hc := cover_bound (hr (r/8) (by omega)) (V \ U) I K hsize hdis
    (hd.mono_left Finset.sdiff_subset) hsep
  exact hc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) ha.le)

theorem bound (h : Ramp ν) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → 8*k ≤ r →
      info r (2*r) ν ≤ info r (2*r+k) ν + ENNReal.ofReal (C * k / r) :=
  Layer.bound hν (h.strip hν)

end Ramp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
