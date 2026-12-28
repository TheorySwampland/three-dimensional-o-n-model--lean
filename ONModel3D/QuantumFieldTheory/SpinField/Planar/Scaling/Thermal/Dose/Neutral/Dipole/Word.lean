module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Minus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Trace

/-! The real dipole word has two opposite points on the first
coordinate axis. Its reflection is matched to the crossing frame
by one dilation and a permutation. -/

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

def position (t : ℝ) : Point 2 := t • axis 0

theorem position_radius (ht : 0 < t) : radius (position t) = t := by
  rw [position,radius_smul ht.le]
  simp [axis,radius,Pi.single_apply]

theorem position_ne (ht : 0 < t) : position t ≠ 0 := by
  intro he
  have hh := position_radius ht
  rw [he] at hh
  exact ht.ne (by simpa [radius] using hh)

theorem opposite (ht : 0 < t) : position t ≠ -position t := by
  intro he
  have hh := congrFun he 0
  simp [position,axis] at hh
  linarith only [ht,hh]

def doublet (ht : 0 < t) (ht' : t < 1) (i : Fin 2) : Word where
  length := 2
  label := fun _ => i
  point := ![position t,-position t]
  distinct := Matrix.injective_pair_iff_ne.mpr (opposite ht)
  nonzero j := by fin_cases j <;> simp [position_ne ht]
  inside j := by fin_cases j <;> simp [radius_neg,position_radius ht,ht']

def order : Equiv.Perm (Fin 4) where
  toFun := ![2,3,1,0]
  invFun := ![3,2,0,1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable (ht : 0 < t) (ht' : t < 1) (i j : Fin 2)

theorem weight :
    (doublet ht ht' i).scale Δ = t ^ (4*Δ) := by
  change (∏ k : Fin 2, radius (![position t,-position t] k)^(2*Δ)) = _
  rw [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,radius_neg,
    position_radius ht,← Real.rpow_add ht]
  ring_nf

theorem labels :
    Fin.append (doublet ht ht' i).label (doublet ht ht' j).label =
      ![j,j,i,i] ∘ order := by
  funext k
  fin_cases k <;> rfl

theorem placed :
    t • (Fin.append (doublet ht ht' i).outer (doublet ht ht' j).point) =
      (point ∘ frame (t^2:ℝ)) ∘ order := by
  have hs : t • inversion (position t) = axis 0 := by
    rw [inversion,position_radius ht,position,smul_smul,smul_smul,
      show t * (t^2)⁻¹ * t = 1 by field_simp,one_smul]
  have hn : t • inversion (-position t) = -axis 0 := by
    rw [inversion,radius_neg,smul_neg,smul_neg]
    exact congrArg Neg.neg hs
  have ha : point 1 = axis 0 := by ext k; fin_cases k <;> simp [point,axis]
  have hb : point (t^2:ℝ) = t • position t := by
    rw [position,smul_smul,← sq]
    ext k
    fin_cases k <;> simp [point,axis,-Complex.ofReal_pow]
  have hc (z : ℂ) : point (-z) = -point z := by ext k; fin_cases k <;> simp [point]
  funext k
  fin_cases k
  · exact hs.trans ha.symm
  · exact hn.trans (by rw [← ha,← hc]; rfl)
  · exact hb.symm
  · change t • (-position t) = point (-(t^2:ℝ) : ℂ)
    rw [smul_neg,hc,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
