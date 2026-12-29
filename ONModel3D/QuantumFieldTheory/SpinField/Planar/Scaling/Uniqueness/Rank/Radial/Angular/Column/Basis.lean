module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Compose

/-! The annular two-point state with a fixed spin component is
the buffered one-spin column with its middle normalization removed.
The input is twisted once to undo the intervening rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg (half pair pair_lt half_twice flip normalized)
open Thermal.Dose.Leg.Insert (site site_radius action action_basis buffer neutral)
open Thermal.Infrared.Replica.Endpoint (field middle column)
open Thermal.Crossing (Spectrum)
open NonGaussian.Pairing (WordBound)

namespace Column

variable {Q : FieldLaw 2} {μ : Spectrum} {i : Fin 3} {k : ℕ} {b : Bool}

variable (r : Thermal.Bond.Radial Q Δ μ) (g : Geometry r.K Δ) (hw : WordBound Q)
include g hw

theorem leg (ht : UnitRadius (buffer k)) (h : Place (separation k) (two (ends i k b)))
    (a : Sheet) (l : Spin.Color a.n) :
    basis (magneticExtension r.K) Δ (pairWord h a 0 l) =
      (buffer k)^Δ • column r.K Δ i k b
        (twist r.K Δ i b (basis (magneticExtension r.K) Δ (a.word l))) := by
  let A := Thermal.Dose.Leg.Insert.action r.K Δ (site_radius (pair i).1)
  change _ = (buffer k)^Δ • A (((buffer k)^Δ)⁻¹ •
    flow (magneticExtension r.K) Δ (buffer k)
      (twist r.K Δ i b (A
        (twist r.K Δ i b (basis (magneticExtension r.K) Δ (a.word l))))))
  unfold A
  rw [map_smul,smul_inv_smul₀ (Real.rpow_pos_of_pos ht.1 Δ).ne',twist_basis g,
    action_basis r g hw,twist_basis g,flow_basis g ht,action_basis r g hw,word ht h]

theorem fixed_color (ht : UnitRadius (buffer k)) (h : Place (separation k) (two (ends i k b)))
    (a : Sheet) :
    pairBasis r.K Δ h a 0 =
      (buffer k)^Δ • column r.K Δ i k b (twist r.K Δ i b (a.value r.K Δ)) := by
  simp only [pairBasis,Sheet.value,part,map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [leg r g hw ht h,smul_comm]

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
