module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Norm

/-! Dilation moves the centered dipole exactly. The normalization
of the two magnetic legs absorbs both radial powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)

variable {s : ℝ} (h : Geometry K Δ) (hs : UnitRadius s) (ht : 0 < t) (ht' : t < 1)
include h hs

theorem flow_vacuum :
    flow (magneticExtension K) Δ s (vacuum K Δ) = vacuum K Δ := by
  have he : s • emptyWord.point = emptyWord.point := by funext i; exact Fin.elim0 i
  rw [vacuum,vector_eq_state,flow_state h.conformal h.bounded hs _ emptyWord.good,
    energy,show (s^Δ)^emptyWord.length = 1 from pow_zero _,one_smul,he]

omit h in
theorem shrunk (ht : 0 < t) (ht' : t < 1) : s*t < 1 :=
  (mul_le_of_le_one_left ht.le hs.2).trans_lt ht'

theorem flow_doublet (i : Fin 2) :
    flow (magneticExtension K) Δ s (vector (magneticExtension K) Δ (doublet ht ht' i)) =
      s^(2*Δ) • vector (magneticExtension K) Δ
        (doublet (mul_pos hs.1 ht) (shrunk hs ht ht') i) := by
  let a := doublet ht ht' i
  let b := doublet (mul_pos hs.1 ht) (shrunk hs ht ht') i
  have he : s • a.point = b.point := by
    change s • (![position t,-position t] : Config 2 2) = ![position (s*t),-position (s*t)]
    funext j
    fin_cases j <;> simp [position,smul_smul]
  rw [vector_eq_state,vector_eq_state,flow_state h.conformal h.bounded hs _ a.good,
    energy_eq _ _ hs.1,show (a.length:ℝ) = 2 by norm_num [a,doublet],he]
  rfl

theorem flow_centered :
    flow (magneticExtension K) Δ s (centered K Δ ht ht') =
      centered K Δ (mul_pos hs.1 ht) (shrunk hs ht ht') := by
  rw [centered,map_sub,flow_vacuum h hs,centered,shell,map_smul,map_sum]
  simp only [flow_doublet h hs ht ht']
  rw [← Finset.smul_sum,smul_smul,shell,show 2 * (s*t) = (2*t)*s by ring,
    Real.mul_rpow (by positivity) hs.1.le,div_mul_eq_mul_div]

def base (K : Kernel 2) (Δ : ℝ) := centered K Δ
  (show (0:ℝ) < 1/2 by norm_num) (by norm_num)

omit hs in
theorem dilate (ht : 0 < t) (ht' : t < 1/2) :
    flow (magneticExtension K) Δ (2*t) (base K Δ) =
      centered K Δ ht (by linarith only [ht']) := by
  have hu : UnitRadius (2*t) := ⟨by positivity,by linarith only [ht']⟩
  rw [base,flow_centered h hu]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
