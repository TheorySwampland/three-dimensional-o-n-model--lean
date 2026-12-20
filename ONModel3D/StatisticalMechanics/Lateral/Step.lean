module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Observable
public import ONModel3D.StatisticalMechanics.Lateral.Speed

/-! Weighted transfer operators for a finite interval of inserted edges,
ising-ii/lateral.md, lines 16–28, and os/vector/surface.md, lines 78–88.
The two end vectors need not have travelled the same distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

def push (D : C(X × X,ℝ)) (G : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => ∫ y, A.T x y * (D (x,y) * G y) ∂A.ρ,by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := A.ρ)
        (f := fun x y => A.T x y * (D (x,y) * G y))
        (A.continuous_link.mul (D.continuous.mul (G.continuous.comp continuous_snd)))
        isCompact_univ⟩

theorem push_apply (D : C(X × X,ℝ)) (G : C(X,ℝ)) (x : X) :
    push A D G x = ∫ y, A.T x y * (D (x,y) * G y) ∂A.ρ := rfl

theorem push_one (G : C(X,ℝ)) : push A 1 G = A.evolve G := by
  ext x
  simp only [push_apply,ContinuousMap.one_apply,one_mul,Transfer.evolve_apply]

theorem pairing_push (D : C(X × X,ℝ)) (F G : C(X,ℝ)) :
    A.pairing F (push A D G) = A.observable D F G := by
  rw [Transfer.observable_apply,Transfer.pairing]
  simp only [push_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  ac_rfl

def run (U : ℤ → C(X × X,ℝ)) (s : ℤ) : ℕ → C(X,ℝ) → C(X,ℝ)
  | 0, G => G
  | n+1, G => push A (U s) (run U (s+1) n G)

theorem run_zero (U : ℤ → C(X × X,ℝ)) (s : ℤ) (G : C(X,ℝ)) : run A U s 0 G = G := rfl

theorem run_succ (U : ℤ → C(X × X,ℝ)) (s : ℤ) (n : ℕ) (G : C(X,ℝ)) :
    run A U s (n+1) G = push A (U s) (run A U (s+1) n G) := rfl

def BoundedStep (D : C(X × X,ℝ)) (c : ℝ) : Prop :=
  ∀ F G, |A.pairing F (push A D G)| ≤ Real.exp (speed A) * Real.exp c *
    Real.sqrt (A.pairing F F) * Real.sqrt (A.pairing G G)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
