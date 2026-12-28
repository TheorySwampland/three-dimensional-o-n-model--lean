module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flow

/-! Write the same centered radial vector for any pair of
interior points. Its scale is their actual distance. -/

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
variable {v w : Point 2} {U : Tensor}

def traceAt (K : Kernel 2) (Δ : ℝ) (x y : Point 2) : Magnetic K Δ :=
  (radius (x-y)^(2*Δ)/2) •
    ∑ j : Fin 2, state (magneticExtension K) Δ ![j,j] ![x,y]

def pairAt (K : Kernel 2) (Δ : ℝ) (x y : Point 2) :=
  traceAt K Δ x y - vacuum K Δ

def shot (K : Kernel 2) (Δ t : ℝ) (v : Point 2) := pairAt K Δ (t • v) (-(t • v))

theorem antipodal (hv : radius v = 1) (ht : 0 < t) (ht' : t < 1) :
    Good (![t • v,-(t • v)] : Config 2 2) := by
  have hr : radius (t • v) = t := by rw [radius_smul ht.le,hv,mul_one]
  have hn : t • v ≠ 0 := by
    intro he
    rw [he] at hr
    exact ht.ne (by simpa [radius] using hr)
  refine ⟨Matrix.injective_pair_iff_ne.mpr ?_,?_,?_⟩
  · intro he
    have hz : (2:ℝ) • (t • v) = 0 := by rw [two_smul,← sub_neg_eq_add,← he,sub_self]
    exact (smul_ne_zero two_ne_zero hn) hz
  · intro j
    fin_cases j <;> simp [hn]
  · intro j
    fin_cases j <;> simp [radius_neg,hr,ht']

theorem trace_axis (ht : 0 < t) (ht' : t < 1) :
    traceAt K Δ (t • unitAxis) (-(t • unitAxis)) = shell K Δ ht ht' := by
  rw [traceAt,radius_antipodal,radius_smul ht.le,axis_unit,mul_one,shell]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  have hl : (doublet ht ht' j).label = ![j,j] := by funext k; fin_cases k <;> rfl
  rw [vector_eq_state]
  erw [hl]
  rfl

theorem shot_axis (ht : 0 < t) (ht' : t < 1) :
    shot K Δ t unitAxis = centered K Δ ht ht' := by
  rw [shot,pairAt,trace_axis ht ht',centered]

variable (h : Geometry K Δ) (hU : U.transpose * U = 1)
include h hU

theorem move_vacuum :
    spatial (magneticExtension K) Δ U (vacuum K Δ) = vacuum K Δ := by
  have he : U.mulVec ∘ emptyWord.point = emptyWord.point := by funext k; exact Fin.elim0 k
  rw [vacuum,vector_eq_state,spatial_state h.conformal hU _ emptyWord.good,he]

theorem move_trace (hg : Good (![v,w] : Config 2 2)) :
    spatial (magneticExtension K) Δ U (traceAt K Δ v w) = traceAt K Δ (U.mulVec v) (U.mulVec w) := by
  rw [traceAt,traceAt,← Matrix.mulVec_sub,radius_mulVec hU,map_smul,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [spatial_state h.conformal hU _ hg]
  exact congrArg (state _ _ _) (by funext i; fin_cases i <;> rfl)

theorem move_shot (hv : radius v = 1) (ht : 0 < t) (ht' : t < 1) :
    spatial (magneticExtension K) Δ U (shot K Δ t v) = shot K Δ t (U.mulVec v) := by
  rw [shot,shot,pairAt,pairAt,map_sub,move_vacuum h hU,move_trace h hU (antipodal hv ht ht'),
    Matrix.mulVec_neg,Matrix.mulVec_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
