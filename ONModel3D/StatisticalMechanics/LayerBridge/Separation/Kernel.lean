module

public import ONModel3D.StatisticalMechanics.LayerBridge.Power

/-! The middle density and the average of a middle-layer test given
the two endpoints, os/vector/bridge.md, lines 97–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open Prism
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

def bridge (r : ℕ) : C(X × X × X,ℝ) :=
  ⟨fun p => power A r p.1 p.2.1 * power A r p.2.2 p.2.1 / power A (2*r+1) p.1 p.2.2,
    (((continuous_power A r).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      ((continuous_power A r).comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)))).div
      ((continuous_power A _).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      (fun p => (power_pos A _ p.1 p.2.2).ne')⟩

theorem bridge_apply (r : ℕ) (x y z : X) : bridge A r (x,y,z) =
    power A r x y * power A r z y / power A (2*r+1) x z := rfl

theorem bridge_pos (r : ℕ) (p : X × X × X) : 0 < bridge A r p :=
  div_pos (mul_pos (power_pos _ _ _ _) (power_pos _ _ _ _)) (power_pos _ _ _ _)

theorem integral_bridge (r : ℕ) (x z : X) : (∫ y, bridge A r (x,y,z) ∂A.ρ) = 1 := by
  simp only [bridge_apply,integral_div]
  change A.pairing (power A r x) (power A r z) / _ = _
  rw [← power_add,← two_mul,div_self (power_pos _ _ _ _).ne']

def center (r : ℕ) (F : C(X,ℝ)) : C(X × X,ℝ) :=
  ⟨fun p => ∫ y, F y * bridge A r (p.1,y,p.2) ∂A.ρ,by
    have hc : Continuous fun q : (X × X) × X =>
        F q.2 * bridge A r (q.1.1,q.2,q.1.2) :=
      (F.continuous.comp continuous_snd).mul ((bridge A r).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk
          (continuous_snd.comp continuous_fst))))
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := A.ρ)
        (f := fun p : X × X => fun y => F y * bridge A r (p.1,y,p.2)) hc isCompact_univ⟩

theorem center_apply (r : ℕ) (F : C(X,ℝ)) (x z : X) :
    center A r F (x,z) = ∫ y, F y * bridge A r (x,y,z) ∂A.ρ := rfl

theorem center_ratio (r : ℕ) (F : C(X,ℝ)) (x z : X) :
    center A r F (x,z) = (∫ y, F y * (power A r x y * power A r z y) ∂A.ρ) /
      power A (2*r+1) x z := by
  simp only [center_apply,bridge_apply,← mul_div_assoc,integral_div]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
