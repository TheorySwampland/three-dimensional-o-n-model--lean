module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Transport
import Mathlib.Tactic.Linarith

/-! Normalize a single actual band reading by its current radius. The pair estimate applies at each retained radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}

namespace Spot

variable (p : Spot)

def read (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t : ℝ) (j : ℕ) :=
  (p.size t j / p.r.val)^δ •
    shadow μ (motif V δ p.x p.r p.color) (p.origin j) (p.size t j)

theorem capped (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t : ℝ) (j : ℕ) :
    Capped μ.toMeasure (p.read μ V δ t j) :=
  ((show Capped μ.toMeasure (motif V δ p.x p.r p.color) from
    ⟨motif_measurable,1,.of_forall motif_le⟩).conditional (info_le _)).scale _

theorem measured (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t : ℝ) (j : ℕ) :
    Measurable[info (p.shell t j)] (p.read μ V δ t j) :=
  measurable_const.mul stronglyMeasurable_condExp.measurable

theorem second (h : Budget μ V δ C) (ht : 4 ≤ t) (hj : j ≤ p.depth ht) :
    Second μ.toMeasure (p.read μ V δ t j) C :=
  h p.x (p.origin j) p.r p.color (p.size t j) (p.lower ht hj) (p.close ht j)

theorem terminal (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (ht : 4 ≤ t) (hd : δ ≤ 1) (hb : 64*t ≤ b) :
    ∀ᵐ ω ∂μ.toMeasure, |p.read μ V δ t (p.depth ht) ω| ≤ b := by
  have hk := p.lower ht (le_refl _)
  have h₁ := p.last ht
  have hu : 1 ≤ p.size t (p.depth ht) / p.r.val :=
    (le_div_iff₀ p.r.property).mpr ((mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 64) p.r.property.le).trans hk)
  have hh := (Real.rpow_le_rpow_of_exponent_le hu hd).trans_eq
    (Real.rpow_one (p.size t (p.depth ht) / p.r.val))
  have hh' := hh.trans (((div_le_iff₀ p.r.property).mpr h₁).trans hb)
  filter_upwards [shadow_le (μ := μ) (y := p.origin (p.depth ht))
    (R := p.size t (p.depth ht)) (f := motif V δ p.x p.r p.color) motif_le] with ω hω
  rw [read,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hu) _)]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hu) _) hω).trans hh'

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
