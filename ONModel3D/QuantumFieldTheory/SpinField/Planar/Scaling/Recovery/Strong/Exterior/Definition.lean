module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Function.L2Space

/-! A real magnetic cylinder uses a bounded continuous function of
finitely many compactly supported magnetic readings in the indicated
region. The positive cube lies across the reflecting plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior

open Critical MeasureTheory QFTInfra.Foundation
open scoped BoundedContinuousFunction

def region : Set (Point 2) :=
  {x | 1 < x 0 ∧ x 0 < 3 ∧ |x 1| < 1 ∧ |x 2| < 1}

def Cylinder (U : Set (Point 2)) (Y : Field 2 → ℝ) : Prop :=
  ∃ (s : Finset (Magnetic.Window U)) (P : (↥s → ℝ) →ᵇ ℝ),
    Y = fun ω => P (s.restrict (Magnetic.record U ω))

variable {U : Set (Point 2)} {Y : Field 2 → ℝ}

theorem Cylinder.continuous (h : Cylinder U Y) : Continuous Y := by
  obtain ⟨s,P,rfl⟩ := h
  exact P.continuous.comp (continuous_pi fun i => continuous_eval_const i.val.val)

theorem Cylinder.measurable (h : Cylinder U Y) : Measurable[Magnetic.info U] Y := by
  obtain ⟨s,P,rfl⟩ := h
  exact P.continuous.measurable.comp
    ((Finset.measurable_restrict s).comp (comap_measurable (Magnetic.record U)))

theorem Cylinder.bounded (h : Cylinder U Y) : ∃ C : ℝ, 0 < C ∧ ∀ ω, ‖Y ω‖ ≤ C := by
  obtain ⟨s,P,rfl⟩ := h
  exact ⟨‖P‖+1, add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos,
    fun _ => (P.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem Cylinder.memLp (h : Cylinder U Y) (μ : Measure (Field 2)) [IsFiniteMeasure μ] :
    MemLp Y 2 μ := by
  obtain ⟨C,_,hC⟩ := h.bounded
  exact MemLp.of_bound h.continuous.measurable.aestronglyMeasurable C (.of_forall hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior
end
