module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Annulus.Insert
import Mathlib.Tactic.Positivity

/-! The uniform bound descends through radial null vectors and extends to a bounded linear insertion for the same cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus

open Critical QFTInfra.Foundation Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress (magneticExtension)
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {z : Point 2}
local notation "K₀" => normalizedKernel Q
local notation "G₀" => magneticExtension (normalizedKernel Q)
variable (s : System Q Δ)


include s in
theorem operator (hw : WickLaw Q Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point 2, 1/8 ≤ radius z → radius z ≤ 1/2 →
      ∀ i : Fin 2, ∃ T : Space G₀ Δ →L[ℝ] Space G₀ Δ, ‖T‖ ≤ C ∧
        ∀ a : Word, T (vector G₀ Δ a) = inserted G₀ Δ z i a := by
  let C := price Δ / (1/8:ℝ)^Δ
  have hC : 0 < C := div_pos (price_pos Δ) (by positivity)
  refine ⟨C,hC,fun z h₁ h₂ i => ?_⟩
  let A := lin (inserted G₀ Δ z i)
  have ha (p : Raw) : ‖A p‖ ≤ C * ‖lift G₀ Δ p‖ := by
    unfold A
    rw [← lin_vector,lin_combine,lin_combine]
    exact insert s hw h₁ h₂ i _ _
  have ht : Controlled G₀ Δ A := ⟨C,ha⟩
  refine ⟨extend A,(extend A).opNorm_le_bound hC.le ?_,fun a => ?_⟩
  · intro x
    refine (dense_lift G₀ Δ).induction_on (p := fun y => ‖extend A y‖ ≤ C * ‖y‖)
      x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro p
    rw [ht.eq]
    exact ha p
  rw [← lift_raw,ht.eq]
  exact lin_raw _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus
end
