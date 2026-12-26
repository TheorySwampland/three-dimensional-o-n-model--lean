module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Pose

/-! Partition the uniform angle field into the two original planes, the centers and the leaves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open Finset MeasureTheory PhaseDiagram
open Four.Stream (Graph Frame History Profile Center Branch frames radial)
open LeeYang (prior)
open scoped ENNReal

abbrev Source (V E I : Type) := ((V ⊕ V) ⊕ Center E) ⊕ I

variable {V E I A : Type}

def separate (e : Source V E I ≃ A) (θ : A → Circle) : Phases V E × (I → Circle) :=
  (((fun i => θ (e (.inl (.inl (.inl i)))),fun i => θ (e (.inl (.inl (.inr i))))),
    fun l => θ (e (.inl (.inr l)))),fun i => θ (e (.inr i)))

variable [Fintype V] [Fintype E] [Fintype I] [Fintype A]

theorem sum_preserving (X Y : Type) [Fintype X] [Fintype Y] :
    MeasurePreserving (fun θ : X ⊕ Y → Circle =>
      (fun i => θ (.inl i),fun j => θ (.inr j))) (XY.product (X ⊕ Y))
      ((XY.product X).prod (XY.product Y)) :=
  measurePreserving_sumPiEquivProdPi (fun _ : X ⊕ Y => XY.uniform)

theorem separate_preserving (e : Source V E I ≃ A) :
    MeasurePreserving (separate e) (XY.product A) ((phases V E).prod (XY.product I)) := by
  have ha := measurePreserving_arrowCongr' (fun _ : A => XY.uniform)
    (fun _ : Source V E I => XY.uniform) e.symm (MeasurableEquiv.refl Circle)
    (fun _ => MeasurePreserving.id XY.uniform)
  have hb := sum_preserving ((V ⊕ V) ⊕ Center E) I
  have hc := (sum_preserving (V ⊕ V) (Center E)).prod (MeasurePreserving.id (XY.product I))
  have hd := ((sum_preserving V V).prod (MeasurePreserving.id (XY.product (Center E)))).prod
    (MeasurePreserving.id (XY.product I))
  exact hd.comp (hc.comp (hb.comp ha))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
