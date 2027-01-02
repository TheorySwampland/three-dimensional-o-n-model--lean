module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The artificial enlargement of the source box only forgets its unused coordinates. Both the cutoff and the finite-volume centering are exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request

open Critical Filter Finset Real Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain)
open Recovery.Letter (Sensor Word)
open TreeJet (Model)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {m N j C k d L : ℕ} {ε σ H M G : ℝ}

variable {A : Type} [Fintype A] {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {Q : Model (↥(domain m (C*j)) → A)}
    {P : Sensor A 0 L} {p : Site}

omit [Fintype A] in
theorem crop_eq (hC : 1 ≤ C)
    (V : Word A (j^2) → Direction) (σ : ℝ)
    (hz : StatisticalMechanics.move p (box ((C*j)^2)) ⊆ domain m (C*j))
    (hv : StatisticalMechanics.move p (box (j^2)) ⊆ domain m (C*j)) :
    (Truncate.cut k (exp (σ/C*(↑(C*j):ℝ))) ∘ Potential.Posterior.crop
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left j hC) 2) V) ∘ crop hz =
      (Truncate.cut k (exp (σ*j)) ∘ V) ∘ crop hv := by
  rw [exponent hC]
  rfl

theorem change (hC : 1 ≤ C) (hM : 0 ≤ M)
    (V : Word A (j^2) → Direction) (σ : ℝ)
    (hz : StatisticalMechanics.move p (box ((C*j)^2)) ⊆ domain m (C*j))
    (hv : StatisticalMechanics.move p (box (j^2)) ⊆ domain m (C*j))
    (h : Reading hc Q P N k d p (exp (H*(↑(C*j):ℝ))) (exp (-M*(↑(C*j):ℝ)))
      (exp (6*(gain ε/C)*(↑(C*j):ℝ)))
      (Relay.center Q ((Truncate.cut k (exp (σ/C*(↑(C*j):ℝ))) ∘ Potential.Posterior.crop
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left j hC) 2) V) ∘ crop hz))) :
    Reading hc Q P N k d p (exp ((H*C)*j)) (exp (-M*j)) (exp (ε*j))
      (Relay.center Q ((Truncate.cut k (exp (σ*j)) ∘ V) ∘ crop hv)) := by
  rw [crop_eq hC V σ hz hv] at h
  obtain ⟨a,f,hf,hm⟩ := h
  have hh : exp (H*(↑(C*j):ℝ)) ≤ exp ((H*C)*j) := by rw [Nat.cast_mul,mul_assoc]
  have he : exp (-M*(↑(C*j):ℝ)) ≤ exp (-M*j) := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left j hC)) (neg_nonpos.mpr hM))
  exact ⟨a,f,hf.mono (Set.Subset.refl _) hh he,
    hm.trans (mul_le_mul_of_nonneg_right (weak hC ε j) (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request
end
