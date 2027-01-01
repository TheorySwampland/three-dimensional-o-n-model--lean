module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Bounds
import Mathlib.Tactic.Positivity
/-! Normalize once by the common layer budget and use the same polynomial sample bound at every degree. -/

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

open MeasureTheory NonGaussian
open Update.Ring (input Step Physical)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η δ D : ℝ} {m n k : ℕ}

def size (n : ℕ) : ℝ := (∑ i : Fin n, (↑((n+1)^2:ℕ):ℝ)^(i.val+1)) + 1

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {H : ℕ → Layers A}

theorem sample (hk : 1 ≤ k) (hD : 0 < D)
    (h : ∀ j ≤ n, Decays p k δ D (H j))
    {i : ℕ} (hi : i ∈ range ((n+1)^2+1)) :
    Decays p k δ (size n) (D⁻¹ • Node.flow H n i) := by
  have hh (j : Fin n) :
      Decays p k δ ((↑((n+1)^2:ℕ):ℝ)^(j.val+1)) ((i:ℝ)^(j.val+1) • D⁻¹ • H j.val) := by
    have hv : Decays p k δ 1 (D⁻¹ • H j.val) := by
      simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using
        (h j.val j.isLt.le).scale D⁻¹
    refine (hv.scale ((i:ℝ)^(j.val+1))).mono le_rfl le_rfl ?_
    rw [mul_one,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)^(j.val+1))]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) _
  rw [Node.flow,smul_sum]
  simp_rw [smul_comm D⁻¹]
  refine (Decays.sum (S := univ) (fun j _ => hh j) hk).mono le_rfl le_rfl
    (le_add_of_nonneg_right zero_le_one)

theorem original {z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    {G : Layers A} {C c : ℝ} {d : ℕ}
    (hD : 1 ≤ D) (hC : 0 ≤ C) (hd : d ≤ n)
    (h : Decays z k c C (Update.Field.raw hc hp d (D⁻¹ • G))) :
    Decays z k c (C*D^(n+1)) (Update.Field.raw hc hp d G) := by
  have he := (Update.Power.raw_form hc hp d).scale D (D⁻¹ • G)
  have hp' := zero_lt_one.trans_le hD
  rw [smul_inv_smul₀ hp'.ne'] at he
  rw [he]
  refine (h.scale _).mono le_rfl le_rfl ?_
  rw [abs_of_pos (pow_pos hp' _),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.succ_le_succ hd)) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
