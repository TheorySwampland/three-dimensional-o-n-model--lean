module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Division
import Mathlib.Tactic.Abel

/-! Normalize the field representative by any scalar while retaining its signed row, and absorb a fixed interpolation factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

theorem Accurate.shift (h : Accurate l y hh S n V G) (a : I → ℝ) :
    Accurate l y hh S n (fun i => V i + a i • (Hilbert.tests (q i)).one) G := by
  refine ⟨h.1,fun k hk => ?_⟩
  obtain ⟨e,he,b,hb,u,hv⟩ := h.2 k hk
  refine ⟨e,he,b,hb,u,?_⟩
  filter_upwards [hv] with i hi
  obtain ⟨Y,hY,h₀⟩ := hi
  refine ⟨Y,hY,?_⟩
  have hc := constant_shifts (d := b) (hh i) (by omega : 1 ≤ 2*k) (a i)
  have ht := Shifts.add hb (by omega : 1 ≤ k) h₀ hc
  rw [add_zero] at ht
  convert ht using 1
  abel

theorem Accurate.scale (h : Accurate l y hh S (n+1) V G) (hy : PositiveScale l y) (c : ℝ) :
    Accurate l y hh S n (fun i => c • V i) (fun i => c • G i) := by
  have hs : Accurate l (fun i => 1*y i) hh S (n+1) V G := by simpa only [one_mul] using h
  have ht := ((hs.node hy le_rfl).scale hy c).divide hy (d := 0)
    (show 0+n < n+1 by omega)
  simpa only [pow_zero,inv_one,one_smul] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
