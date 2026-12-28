module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Bound

/-! The symmetric insertion at radius one half is a bounded
operator on the magnetic Hilbert space of the chosen cluster.
Its action on every word fixes its normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

def letter (K : Kernel 2) (Δ : ℝ) (hz : radius z = 1/2) (a : Word) : Magnetic K Δ :=
  (Buffer.weight Δ a)⁻¹ • basis (magneticExtension K) Δ (step hz 0 a)

def action (K : Kernel 2) (Δ : ℝ) (hz : radius z = 1/2) :
    Magnetic K Δ →L[ℝ] Magnetic K Δ :=
  extend (lin (letter K Δ hz))

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) (hw : WordBound Q) (hz : radius z = 1/2)
include h hw

theorem control :
    Controlled (magneticExtension r.K) Δ (lin (letter r.K Δ hz)) := by
  refine ⟨price Δ,fun p => ?_⟩
  rw [← lin_vector,lin_combine,lin_combine]
  let w := fun i : p.support => i.val
  let c := fun i : p.support => p i.val / Buffer.weight Δ i.val
  have ha := symmetric_bound (price_pos Δ) (step hz 0) (basis (magneticExtension r.K) Δ)
    (orbit r h hw hz 0) (Buffer.symmetric h.conformal hz 0) w c
  have he : combine w c (basis (magneticExtension r.K) Δ) =
      combine w (fun i => p i.val) (vector (magneticExtension r.K) Δ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [basis,smul_smul,show c j * Buffer.weight Δ (w j) = p j.val from
      div_mul_cancel₀ _ (weight_pos _ _).ne']
  rw [he] at ha
  simpa only [combine,c,w,Function.comp_apply,letter,smul_smul,div_eq_mul_inv] using ha

theorem action_word (a : Word) :
    action r.K Δ hz (vector (magneticExtension r.K) Δ a) =
      (mass Δ z * energy Δ a.length shrink) •
        vector (magneticExtension r.K) Δ (step hz 0 a) := by
  rw [action,← lift_raw,(control r h hw hz).eq,lin_raw,letter,basis,weight_step,
    smul_smul,mul_comm _ (Buffer.weight Δ a),inv_mul_cancel_left₀ (weight_pos _ _).ne']

theorem action_basis (a : Word) :
    action r.K Δ hz (basis (magneticExtension r.K) Δ a) =
      basis (magneticExtension r.K) Δ (step hz 0 a) := by
  rw [basis,map_smul,action,← lift_raw,(control r h hw hz).eq,lin_raw,letter,
    smul_inv_smul₀ (weight_pos _ _).ne']

theorem self_adjoint : (action r.K Δ hz).adjoint = action r.K Δ hz := by
  apply clm_ext_vector
  intro a
  apply smul_right_injective _ (weight_pos Δ a).ne'
  dsimp only
  rw [← map_smul,← map_smul]
  change (action r.K Δ hz).adjoint (basis _ _ a) = action _ _ hz (basis _ _ a)
  apply inner_vector_ext
  intro b
  apply mul_left_cancel₀ (weight_pos Δ b).ne'
  rw [← real_inner_smul_right,← real_inner_smul_right,ContinuousLinearMap.adjoint_inner_left]
  change ⟪basis _ _ a,action _ _ hz (basis _ _ b)⟫_ℝ =
    ⟪action _ _ hz (basis _ _ a),basis _ _ b⟫_ℝ
  rw [action_basis r h hw,action_basis r h hw,Buffer.symmetric h.conformal hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
