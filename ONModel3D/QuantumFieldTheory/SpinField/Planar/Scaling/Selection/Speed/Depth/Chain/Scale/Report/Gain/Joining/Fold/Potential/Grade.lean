module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Build

/-! The direct zeroth column and higher sampled values have exactly their assigned degrees. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Pair Form extract)
open Actual.Jet (Field Law Graded point layers curve assemble assembled point_grade)
open Meet.Reading (positive Hilbert)
open Word.Arm (Sampling)
open scoped Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m s n d : ℕ} {κ : ℝ}
    {q : ℕ → Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {hκ : 0 < κ} {hq : ∀ i, Lower (q i) κ}
    {Y V : X → Actual.Jet.Field q} {F D : X → Law A s}

open Actual.Jet (Solve Output raw recursive_choice basis assemble_map)
variable {u : ∀ n, Sampling X (n+1)} {w : Solve q s X} {ξ : X}

variable {w₀ : Solve q s X}
    (hy : Actual.Jet.Built hc hκ hq u w₀ Y F)
    (hb : Built hc hκ hq u w ξ Y F V D)

open Actual.Jet (canonical scalar_multiple)
open Meet.Weight (Coeff)

theorem constant_grade {E : Type} [AddCommGroup E] [Module ℝ E] (v : E) :
    Graded 0 (fun _ : X => v) := by
  let p : Coeff X ℝ 0 := ContinuousMultilinearMap.constOfIsEmpty ℝ _ 1
  simpa only [p,ContinuousMultilinearMap.constOfIsEmpty_apply,one_smul] using scalar_multiple p v

namespace Built

include hb

theorem potential_grade (n j : ℕ) : Graded n (fun x => V x n j) := by
  cases n with
  | zero =>
    rw [show (fun x => V x 0 j) = fun _ : X => Y ξ 0 j from
      funext fun x => congrFun (hb.initial x).1 j]
    exact constant_grade _
  | succ n =>
    rw [show (fun x => V x (n+1) j) =
      assemble (u n) (fun i => (atSample hc hκ hq u w Y F V D n i).1 j)
      from funext fun x => (hb.next n x j).1]
    exact assembled _ _

theorem row_grade (n j : ℕ) : Graded n (fun x => D x n j) := by
  cases n with
  | zero =>
    rw [show (fun x => D x 0 j) = fun _ : X => F ξ 0 j from
      funext fun x => congrFun (hb.initial x).2 j]
    exact constant_grade _
  | succ n =>
    rw [show (fun x => D x (n+1) j) =
      assemble (u n) (fun i => (atSample hc hκ hq u w Y F V D n i).2 j)
      from funext fun x => (hb.next n x j).2]
    exact assembled _ _

include hy in
theorem grade [FiniteDimensional ℝ X] (n j : ℕ) :
    Graded n (fun x => source hc hκ hq (Y x) (F x) (V x) (D x) n j) :=
  graded_source hc hκ hq (fun i => (Word.Arm.sampling X i).some) j
    (fun i _ => point_grade hκ hq j i (hy.forward i j) (hy.backward i (j+1)))
    (fun i _ => ((hb.potential_grade i j).map (canonical (positive (hq j) hκ))).pair
      (hb.row_grade i (j+1)))

end Built


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
