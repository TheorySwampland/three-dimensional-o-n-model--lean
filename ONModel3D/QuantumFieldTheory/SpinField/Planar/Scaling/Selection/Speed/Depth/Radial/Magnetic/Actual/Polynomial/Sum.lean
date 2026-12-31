module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import Mathlib.Tactic.Positivity

/-! Summing the actual layers commutes with a finite scalar
substitution, with separate convergence witnesses at each degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Finset Reference
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays canon canon_hasSum)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update (Layers)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {V : Hilbert p} {H : Layers A} {d D : ℝ}

def Converges (p : Letters A) (H : Layers A) (V : Hilbert p) :=
  HasSum (fun r => (Hilbert.tests p).expand (box r) (H r)) V

theorem Converges.field (hp : ∀ S x, 0 < entries p S x)
    (h : Source.Bound p 2 d D V) (hd : 0 < d) :
    Converges p (canon hp V) V :=
  canon_hasSum hp V (half_pos hd) (by norm_num : 2 ≤ 2*2) (h.canonical hp one_le_two hd)

theorem Converges.layers (hd : 0 < d) (h : Decays p 2 d D H) :
    Converges p H (summed p H) :=
  summed_hasSum (k := 1) hd le_rfl h

theorem Converges.sum [Fintype I] {f : I → Layers A} {g : I → Hilbert p}
    (h : ∀ i, Converges p (f i) (g i)) (a : I → ℝ) :
    summed p (∑ i, a i • f i) = ∑ i, a i • g i := by
  unfold Converges at h
  have ht := hasSum_sum (s := univ) fun i _ => (h i).const_smul (a i)
  refine HasSum.tsum_eq (f := fun r => (Hilbert.tests p).expand (box r)
    ((∑ i, a i • f i) r)) ?_
  refine ht.congr_fun fun r => ?_
  simp only [Finset.sum_apply,Pi.smul_apply,← Meet.Correction.expand_apply,map_sum,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
