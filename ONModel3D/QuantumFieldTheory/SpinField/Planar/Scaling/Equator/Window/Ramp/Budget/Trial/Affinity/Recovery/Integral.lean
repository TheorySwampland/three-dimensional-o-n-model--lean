module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Pin

/-! Normalize the joint reading once and the product reading
twice. Each numerator uses the two axes selected for the records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState kernel kernel_nonneg kernel_support continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored renaming spin → lattice
open Shift (Pair Test)

variable {Λ A B U V I O : Finset Site} {F : Pair}

variable (u : BondState A) (v : BondState B)

def primary (Λ : Finset Site) (u : BondState A) (v : BondState B) (F : Pair) (w z : Circle) :=
  ∫ a, ∫ b, read Λ u v F (spin w a) (spin z b) *
    Affinity.even (region Λ A) (region Λ B) (density Λ) a (spin (w⁻¹*z) b)
      ∂XY.product ↥Λ ∂XY.product ↥Λ

def independentWeight (Λ : Finset Site) (u : BondState A) (v : BondState B) (F : Pair)
    (w z : Circle) :=
  ∫ a, ∫ b, read Λ u v F (spin w a) (spin z b) *
    (pinned (region Λ A) (density Λ) a * pinned (region Λ B) (density Λ) b)
      ∂XY.product ↥Λ ∂XY.product ↥Λ

theorem coupled_eq (w z : Circle) (o : ↥Λ) (ha : A ⊆ Λ) (hb : B ⊆ Λ)
    (hu : U ⊆ A) (hv : V ⊆ B) (hd : Disjoint A B) (hf : Test U V F) :
    coupled (XY.freeLaw betaChi Λ) u v F = primary Λ u v F w z / total Λ := by
  have he := diagonal (region_disjoint hd) (density_continuous Λ)
    (continuous_read u v Λ hf) (read_left u v ha hu hf) (read_right u v hb hv hf)
  have hm := shifted (region Λ A) (region Λ B) (Angle.start Λ) (Angle.stop Λ)
    (fun _ => betaChi) w z (continuous_read u v Λ hf) (read_neg u v o hb hv hf)
  exact (diagonal_law Λ (continuous_weighted u v hf)).trans
    (congrArg (· / total Λ) (he.trans hm))

theorem separate_eq (w z : Circle) (ha : A ⊆ Λ) (hb : B ⊆ Λ)
    (hu : U ⊆ A) (hv : V ⊆ B) (hf : Test U V F) :
    separate (XY.freeLaw betaChi Λ) u v F = independentWeight Λ u v F w z / (total Λ)^2 := by
  have he := independent (density_continuous Λ) (continuous_read u v Λ hf)
    (read_left u v ha hu hf) (read_right u v hb hv hf)
  have hm := separate_shift (region Λ A) (region Λ B) (Angle.start Λ) (Angle.stop Λ)
    (fun _ => betaChi) w z (read Λ u v F)
  exact (product_law Λ (continuous_weighted u v hf)).trans
    (congrArg (· / (total Λ)^2) (he.trans hm))

theorem ratio {P Q Z C : ℝ} (hz : 0 < Z) (h : |P*Z-Q| ≤ C*Q) :
    |P/Z-Q/Z^2| ≤ C * (Q/Z^2) := by
  rw [show P/Z-Q/Z^2 = (P*Z-Q)/Z^2 by field_simp,abs_div,abs_of_nonneg (sq_nonneg Z),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
end
