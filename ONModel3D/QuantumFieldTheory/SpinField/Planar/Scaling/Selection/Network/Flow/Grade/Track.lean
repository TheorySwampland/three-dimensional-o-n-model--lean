module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Pairing

/-! All unmarked powers of the free radial action and of the Hilbert space contraction agree on direct states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

variable {B : Spacing}

def shorter (hB : 1 < B.val) (x : Label) := label ((unit_inv hB).word x.val)

def reduced (B τ : Spacing) := lens B 1 * τ

theorem reduce_direct (hB : 1 < B.val) (y : Label) (τ : Spacing) :
    Slot.shrinkBy (lens B 1) (direct y τ) = direct (shorter hB y) (reduced B τ) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Sum.inl ((lens B 1).val • y.val.point i,reduced B τ,y.val.label i) =
    (Sum.inl (B.val⁻¹ • y.val.point i,reduced B τ,y.val.label i) : Item)
  rw [Letter.Period.Magnetic.Short.lens_val,pow_one]

theorem reduce_mass (hB : 1 < B.val) (y : Label) (τ : Spacing) :
    mass δ (shorter hB y) (reduced B τ) =
      mass δ y τ * energy δ y.val.length B.val⁻¹ := by
  change (((lens B 1).val * τ.val)^δ)^y.val.length = _
  rw [Letter.Period.Magnetic.Short.lens_val,pow_one,mul_comm,
    Real.mul_rpow τ.property.le (inv_pos.mpr B.property).le,mul_pow]
  rfl

theorem reduce_flow (s : Data Q K δ) (hB : 1 < B.val) (y : Label) (τ : Spacing) :
    radial K δ B.val (mass δ y τ • point K δ y) =
      mass δ (shorter hB y) (reduced B τ) • point K δ (shorter hB y) := by
  rw [map_smul,reduce_mass,mul_smul,radial,point,
    flow_vector s.conformal s.bounded (unit_inv hB),point,vector_eq_state]
  rfl

def Tracks (K : Kernel 2) (δ : ℝ) (B : Spacing) (u : Mark.Space ℝ) (v : Hall K δ) : Prop :=
  ∀ (n : ℕ) (x : Label) (τ : Spacing),
    view (law K δ) (reverse x τ) ((Mark.radial ℝ B ^ n) u) =
      reflected δ x τ * ⟪point K δ x,(radial K δ B.val ^ n) v⟫

theorem tracks_direct (s : Data Q K δ) (hB : 1 < B.val) (y : Label) (σ : Spacing) :
    Tracks K δ B (word ℝ (direct y σ)) (mass δ y σ • point K δ y) := by
  intro n
  induction n generalizing y σ with
  | zero =>
    intro x τ
    rw [pow_zero,pow_zero]
    exact plate_pair s x y τ σ
  | succ n ih =>
    intro x τ
    rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,
      reduce_flow s hB]
    have he : Mark.radial ℝ B (word ℝ (direct y σ)) =
        word ℝ (direct (shorter hB y) (reduced B σ)) := by
      rw [← reduce_direct]
      exact Mark.move_word ℝ _ _
    rw [he]
    exact ih _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
