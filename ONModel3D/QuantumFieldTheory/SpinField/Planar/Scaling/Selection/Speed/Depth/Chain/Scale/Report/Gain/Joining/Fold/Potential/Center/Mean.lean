module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Channel

/-! The moving expectation of a series tests the lower coefficients on the available box. Constants are removed exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Center

open Chain.Scale.Report.Gain.Carrier (canon canon_sum layer_size)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand)
open Chain.Scale.Report.Gain.Carrier.Feedback (expand_one)
open Actual.Reverse (Test Row lift Cost normAt)
open Actual.Jet (Graded canonical)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s n k a : ℕ} {d D B : ℝ} {q : Letters A}
    (hp : ∀ S x, 0 < entries q S x)

set_option maxHeartbeats 700000


def observe (s : ℕ) : Hilbert q →ₗ[ℝ] Test A s where
  toFun X x := (Hilbert.sample q hp).average (box s) x X
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem observe_eq (s : ℕ) (X : Hilbert q) :
    observe hp s X = partialWord (canon hp X) s := by
  let Q := Hilbert.sample q hp
  have he := partial_expand q (canon hp X) s
  rw [canon_sum,Q.localize_apply] at he
  funext x
  have h := congrArg (Q.average (box s) x) he
  rw [Meet.Reading.Sample.projection,Q.average_expand (Subset.refl _),
    Q.average_expand (Subset.refl _)] at h
  exact h.symm

theorem observe_one (s : ℕ) : observe hp s (Hilbert.tests q).one = 1 :=
  funext fun x => (Hilbert.sample q hp).average_one (box s) x

theorem base (s : ℕ) (X : Hilbert q) :
    (Hilbert.sample q hp).law ((Hilbert.tests q).expand (box s) (observe hp s X)) =
      (Hilbert.sample q hp).law X := by
  rw [observe_eq,partial_expand,canon_sum,Meet.Reading.Sample.localize_law]

def mean (F : ℕ → Row A s) (V : ℕ → Hilbert q) (n : ℕ) : ℝ :=
  (Hilbert.sample q hp).law (V n) +
    ∑ j ∈ range n, F j (observe hp s (V (n-(j+1))))

def adjust (F : ℕ → Row A s) (V : ℕ → Hilbert q) (n : ℕ) : Hilbert q :=
  V n - mean hp F V n • (Hilbert.tests q).one

theorem normalize {F : ℕ → Row A s} (V : ℕ → Hilbert q)
    (h : ∀ j < n, F j 1 = 0) : mean hp F (adjust hp F V) n = 0 := by
  have he (j : ℕ) (hj : j ∈ range n) :
      F j (observe hp s (adjust hp F V (n-(j+1)))) =
      F j (observe hp s (V (n-(j+1)))) := by
    rw [adjust,map_sub,map_smul,observe_one,map_sub,map_smul,h j (mem_range.mp hj),
      smul_zero,sub_zero]
  rw [mean,sum_congr rfl he,adjust,map_sub,map_smul,(Hilbert.sample q hp).law_one,smul_eq_mul,
    mul_one,mean]
  abel

theorem first (F : ℕ → Row A s) {V : ℕ → Hilbert q} (h : Physical.Centered (V 0)) :
    adjust hp F V 0 = V 0 := by
  have he : (Hilbert.sample q hp).law (V 0) = 0 := h
  rw [adjust,mean,he,range_zero,sum_empty,zero_add,zero_smul,sub_zero]

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
