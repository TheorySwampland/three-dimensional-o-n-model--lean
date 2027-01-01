module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Operation

/-! Read the retained terms of the whole-cell series, with exactly one extra factor of the scalar parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Actual.Update (Layers vary)
open Actual.Update.Power (centralMap center)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s d n N k M : ℕ} {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

def marked (s d : ℕ) := direction hc hq hz s (d+1)

open Meet.Reading (positive)
open Actual.Jet (point)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem comparison {T : ℕ → Input A s → Pair A s}
    (hT : ∀ d, Form (d+2) (T d)) (hp : ∀ d w v (a : ℝ), T d (w,a • v) = a • T d (w,v))
    (u v : ℕ → Pair A s) (n : ℕ) :
    (∑ d ∈ range n, extract ((n+1)^2) (n+1) (fun t => T d (joint u v n t))) =
      ∑ d ∈ range n, extract ((n+1)^2) n (fun t => T d (curve u n t,signal v n t)) := by
  refine sum_congr rfl fun d hd => ?_
  exact shift (hT d) (Nat.succ_le_succ (mem_range.mp hd)) u v (hp d)

variable {p : ℕ → Letters A} {κ : ℝ} (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)

theorem error (Y : Jet.Field p) (F : Jet.Law A s) (V : Jet.Field p) (T : Jet.Law A s)
    (i D N : ℕ) (hD : N ≤ D) (t : ℝ) :
    let u := point hκ hp Y F i
    let v := point hκ hp V T i
    let Q := marked hc (positive (hp i) hκ) (positive (hp (i+1)) hκ) s
    (∑ d ∈ range D, Q d (curve u N t,curve v N t)) -
      curve (fun n => source hc hκ hp Y F V T n i) N t = t^(N+1) • tail u v Q D N t := by
  intro u v Q
  have hQ : ∀ d, Form (d+2) (Q d) := fun d => direction_form hc _ _ _ (d+1)
  have hv (d w v) (a : ℝ) : Q d (w,a • v) = a • Q d (w,v) := marked_smul hc _ _ _ _ _ _
  have hs : (fun n => source hc hκ hp Y F V T n i) =
      (fun n => ∑ d ∈ range n, extract ((n+1)^2) (n+1) (fun x => Q d (joint u v n x))) :=
    funext fun n => (comparison hQ hv u v n).symm
  rw [hs]
  exact decomposition u v Q hQ hD t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
