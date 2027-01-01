module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Column
import Mathlib.Tactic.Positivity

/-! Use the field and row estimates of any solved column at each fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Jet (Run layers Solve Law Fields Laws Solvers factor assemble_forward assemble_backward
  factor_pos factor_le tilt fade maximum maximum_pos following Tame input next_weight)
open Filter Finset Reference
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}

theorem Column.tame (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T) (n : ℕ) : Tame l R q (following q) (input hκ hq V T n) := by
  obtain ⟨j,t,hj,hb'⟩ := h.backward n
  refine ⟨j,t,hj,fun k hk => ?_⟩
  obtain ⟨d,hd,hf⟩ := h.forward n k hk
  refine ⟨d/2,half_pos hd,fun γ hγ => ?_⟩
  obtain ⟨B,hB,hb'⟩ := hb' γ hγ
  obtain ⟨C,hC,hf⟩ := hf γ hγ
  have hp := Source.factor_pos hd
  refine ⟨Source.factor d*C+B*exp γ,by positivity,?_⟩
  filter_upwards [hb',hf] with s hb' hf x hx i hi
  have h₀ := (hf x hx i hi.le).canonical
    (positive (hq s i) hκ) (by omega) hd
  have h₁ := hb' x hx (i+1) hi
  rw [add_mul]
  refine ⟨h₀.mono (by omega) le_rfl ?_,
    h₁.mono (mul_pos hB (discount_pos _ _)).le le_rfl le_rfl ?_⟩
  · rw [← mul_assoc]
    exact le_add_of_nonneg_right (mul_pos (mul_pos hB (Real.exp_pos _)) (discount_pos _ _)).le
  refine (mul_le_mul_of_nonneg_left (next_weight hγ.le i (R s)) hB.le).trans ?_
  rw [← mul_assoc]
  exact le_add_of_nonneg_left (mul_pos (mul_pos hp hC) (discount_pos _ _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
