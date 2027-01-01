module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Difference
import Mathlib.Tactic.Abel
/-! The linear and nonlinear remainders are localized exactly once. Remove one scalar from the entire centered nonlinear contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

open Recovery.Layer.Band.Tree (combine)
open Feedback (summed)
open Tier (lo)
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k s : ℕ} {K : Channel (width m) A} {p z : Letters A} {δ D : ℝ}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hz : ∀ S x, 0 < entries z S x)

open Tier (zeroMean zeroMean_sum)
open Update.Field (increment increment_sum)

theorem linear_error [Nonempty A] (hh : Homogeneous p) (ht : K.push p = z)
    (hk : 2 ≤ k) (hδ : 0 < δ) {V : Hilbert p} (h : Decays p k δ D (canon hp V)) (s : ℕ) :
    NormLE z k ((box m).card * (D*exp (-(δ*↑(s+1:ℕ)))))
      (lo hz s (advance hh hp ht V) -
        (Hilbert.tests z).expand (box s) (Update.potential hc hp s 0 (canon hp V))) := by
  have hv := layers_tail hk hδ h (s+1)
  have hs : summed p (canon hp V) = V := (canon_hasSum hp V hδ hk h).tsum_eq
  rw [hs,canon_sum] at hv
  rw [← linear hc hp hz hh ht,← map_sub,← map_sub]
  exact (hv.propagate hh hp ht (by omega)).localize hz (by omega) s

theorem global_error (hk : 2 ≤ k) (hδ : 0 < δ) {G : Layers A}
    (h : Decays z (2*k) δ D (increment G)) :
    ∃ b : ℝ, ∀ s, NormLE z k (D*exp (-(δ*↑(s+1:ℕ))))
      (lo hz s (summed z (zeroMean z (increment G))) -
        (Hilbert.tests z).expand (box s) (fun x => G s x + b)) := by
  obtain ⟨a,ha⟩ := zeroMean_sum hδ (by omega : 1 ≤ k) h
  refine ⟨-a,fun s => ?_⟩
  have hv := layers_tail hk hδ (h.mono (by omega) le_rfl le_rfl) (s+1)
  rw [increment_sum] at hv
  have hh : summed z (zeroMean z (increment G)) -
      (Hilbert.tests z).expand (box s) (fun x => G s x + -a) =
      summed z (increment G) - (Hilbert.tests z).expand (box s) (G s) := by
    rw [show (fun x => G s x + -a) = fun x => G s x - a from funext (fun _ => (sub_eq_add_neg ..).symm),expand_scalar_sub,
      ← ha]
    abel
  rw [← hh] at hv
  have ht := hv.localize hz (by omega) s
  rw [map_sub,fixed_expand hz _ s le_rfl] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
