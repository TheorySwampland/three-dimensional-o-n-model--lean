module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series

/-! At variation degree n only lower degrees appear in the nonlinear source. The background starts at order one and the insertion starts at order zero. -/

@[expose] public section
noncomputable section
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
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    {Y V : X → Actual.Jet.Field q} {F D : X → Law A s}

def signal (v : ℕ → Pair A s) (n : ℕ) (t : ℝ) : Pair A s :=
  ∑ i : Fin n, t^i.val • v i.val

def term (y v : ℕ → Pair A s) (j n d : ℕ) :=
  extract ((n+1)^2) n fun t =>
    direction hc (positive (hq j) hκ) (positive (hq (j+1)) hκ) s (d+1)
      (curve y n t,signal v n t)

def source (Y : Actual.Jet.Field q) (F : Law A s) (V : Actual.Jet.Field q) (D : Law A s) (n j : ℕ) :=
  ∑ d ∈ range n, term hc hκ hq (point hκ hq Y F j) (point hκ hq V D j) j n d

theorem source_zero (Y : Actual.Jet.Field q) (F : Law A s) (V : Actual.Jet.Field q) (D : Law A s) (j : ℕ) :
    source hc hκ hq Y F V D 0 j = 0 := by rw [source,range_zero,sum_empty]

theorem source_congr (Y : Actual.Jet.Field q) (F : Law A s) {V V' : Actual.Jet.Field q} {D D' : Law A s}
    (n : ℕ) (hv : ∀ i < n, V i = V' i) (hd : ∀ i < n, D i = D' i) :
    source hc hκ hq Y F V D n = source hc hκ hq Y F V' D' n := by
  funext j
  have he (t : ℝ) : signal (point hκ hq V D j) n t = signal (point hκ hq V' D' j) n t := by
    apply sum_congr rfl
    intro i _
    rw [point,layers,hv i i.isLt,hd i i.isLt]
    rfl
  simp only [source,term,he]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
