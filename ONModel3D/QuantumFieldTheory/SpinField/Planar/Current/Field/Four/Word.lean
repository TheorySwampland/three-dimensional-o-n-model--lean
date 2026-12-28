module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Torus
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! Fourier words of a physical rotor and their values in the selected
positive-field state. The word can be unbalanced and labels may repeat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open Susceptibility.Average PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Growth (table labels)
open FixedCenter.Large.Response (integral_fieldLaw_eq_mean)
open Critical.Activation (fieldState)
open Critical.Charge (coord)
open scoped Topology ComplexConjugate

variable {V I E : Type} {h : ℝ}

def word (p : I → V) (P : Multiset I) : XY.Charge V :=
  (P.map fun x => XY.evaluation (p x)).prod

theorem point_coord (s : Spin 2) : (XY.point s : ℂ) = coord 0 1 s := by
  apply Complex.ext
  · simpa [XY.re,coord] using FixedCenter.Large.Plane.re_point s
  · simpa [XY.im,coord] using FixedCenter.Large.Plane.im_point s

theorem word_point [Fintype V] (p : I → V) (P : Multiset I) (σ : V → Spin 2) :
    (word p P (XY.points V σ) : ℂ) = (P.map fun x => coord 0 1 (σ (p x))).prod := by
  induction P using Multiset.induction_on with
  | empty => simp [word]
  | cons x P ih =>
    rw [word,Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons]
    change (XY.point (σ (p x)) * word p P (XY.points V σ) : Circle).val = _
    rw [Circle.coe_mul,point_coord,ih]

theorem word_div [Fintype V] (p : I → V) (P M : Multiset I) (σ : V → Spin 2) :
    (((word p P / word p M : XY.Charge V) (XY.points V σ)) : ℂ) =
      (P.map fun x => coord 0 1 (σ (p x))).prod *
      (M.map fun x => conj (coord 0 1 (σ (p x)))).prod := by
  change ((word p P (XY.points V σ) / word p M (XY.points V σ) : Circle) : ℂ) = _
  rw [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,word_point,word_point,
    map_multiset_prod,Multiset.map_map]
  rfl

theorem torus_word (L : Side) (hh : 0 ≤ h) (P M : Multiset Site) :
    table 0 1 (fieldState betaChi (project L) (N := 2) 0 h) P M =
      (rotor L hh).read (word (project L) P / word (project L) M) := by
  have hc : Continuous fun σ : SpinConfiguration 2 => (labels 0 1 P M σ).re :=
    Complex.continuous_re.comp (Decay.Growth.Chain.continuous_labels
    (N := 2) 0 1 P M)
  rw [Decay.Growth.Chain.table_eq,fieldState,integral_periodLaw _ _ hc,integral_fieldLaw_eq_mean,
    Rotor.read_spin,rotor_spin]
  refine congrArg _ (funext fun σ => ?_)
  rw [XY.re,word_div]
  rfl

theorem word_limit (hh : 0 < h) (P M : Multiset Site) :
    Tendsto (fun L : Side => (rotor L hh.le).read
      (word (project L) P / word (project L) M)) atTop (𝓝 (table 0 1 (state h) P M)) :=
  (Decay.Growth.Chain.tendsto_table (state_limit hh) 0 1 P M).congr
    (fun L => torus_word L hh.le P M)

theorem word_nonneg (hh : 0 < h) (P M : Multiset Site) :
    0 ≤ table 0 1 (state h) P M :=
  ge_of_tendsto' (word_limit hh P M) fun L => (rotor L hh.le).read_nonneg _

def fourCharge (h : ℝ) (a b c d : Site) : ℝ :=
  table 0 1 (state h) {a,a,c,c} {b,b,d,d}

theorem four_limit (hh : 0 < h) (a b c d : Site) :
    Tendsto (fun L : Side => quartic (rotor L hh.le)
      (project L a) (project L b) (project L c) (project L d))
      atTop (𝓝 (fourCharge h a b c d)) := by
  refine (word_limit hh {a,a,c,c} {b,b,d,d}).congr fun L => ?_
  simp only [quartic,word,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_singleton,Multiset.prod_singleton,sq,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
