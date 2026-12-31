module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
import Mathlib.Tactic.Abel

/-! A small change in a physical forward defect is inexpensive in
the quotient by scalar and shift terms. Only the difference of the
two nonlinear sources needs a quantitative tail bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Finset Filter Reference
open Meet.Reading (Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays canon summed_scale summed_sum)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average average_apply average_carry
  average_input zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update (Layers Invariant)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hh : Homogeneous p} {β : Group3 →* Equiv.Perm A}
    {m k n : ℕ} {K : Channel (width m) A} {b d D E B : ℝ} {H G : Layers A}
    {X Y Z : Hilbert p}

open Chain.Scale.Report.Gain.Carrier.Balance (NormLE ApproxShifts flow slim_layers)
open Chain.Scale.Report.Gain.Carrier.Tier (lp_smul)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)

variable {hp : ∀ S x, 0 < entries p S x} {C c : ℝ}

theorem scale_approx (hk : 1 ≤ k) (h : ApproxShifts hh hp k d D E X) (c : ℝ) :
    ApproxShifts hh hp k d (|c| * D) (|c| * E) (c • X) := by
  obtain ⟨a,f,hf,he⟩ := h
  refine ⟨c*a,fun i => c • f i,fun i => (hf i).smul hk c,?_⟩
  have ht := lp_smul he c
  simp only [smul_sub,smul_add,smul_smul,flow,smul_sum,map_smul] at ht ⊢
  exact ht

theorem norm_bound (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    (h : Source.Bound p k d D X) : NormLE p (2*k) (2*D) X := by
  obtain ⟨w,hw,rfl⟩ := h
  exact (slim_layers hp (by omega) hd hw).whole

theorem norm_difference (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    (h : Decays p (2*k) d D (H-G))
    (hg : HasSum (fun r => (Hilbert.tests p).expand (box r) (G r)) (summed p G)) :
    NormLE p (2*k) (2*D) (summed p H - summed p G) := by
  have he : summed p H = summed p (H-G) + summed p G := by
    refine HasSum.tsum_eq (f := fun r => (Hilbert.tests p).expand (box r) (H r)) ?_
    refine ((summed_hasSum hd hk h).add hg).congr_fun fun r => ?_
    simp only [Pi.sub_apply,← Meet.Correction.expand_apply,map_sub,sub_add_cancel]
  rw [he,add_sub_cancel_right]
  exact (slim_layers hp (by omega) hd h).whole

theorem perturb (hk : 1 ≤ k) (hd : 0 < d) (hc : 0 < c)
    (h₁ : ApproxShifts hh hp (2*k) b B E (X+Y-summed p H))
    (h₂ : Source.Bound p k d C (X-summed p G))
    (h₃ : Decays p (2*k) c D (H-G))
    (hg : HasSum (fun r => (Hilbert.tests p).expand (box r) (G r)) (summed p G)) :
    ApproxShifts hh hp (2*k) b B (2*D+2*C+E) Y := by
  have he := (norm_difference hp hk hc h₃ hg).sub (norm_bound hp hk hd h₂) (by omega)
  rw [show summed p H - summed p G - (X - summed p G) = Y - (X+Y-summed p H) by abel] at he
  exact h₁.perturb he (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
