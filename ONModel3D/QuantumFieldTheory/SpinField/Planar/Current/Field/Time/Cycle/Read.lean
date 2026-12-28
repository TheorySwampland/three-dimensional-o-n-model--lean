module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice
import Mathlib.Tactic.Abel

/-! Embed closed components in the weak state, using coincident auxiliary endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open NonGaussian.Relative (block)
open NonGaussian.Relative.Weak (State Spaced source)
open NonGaussian.Bridge.Arm (labels labels_nil labels_cons relabel_labels)
open NonGaussian.Dipole.Label (doubles Far)
open NonGaussian.NearLeg (width width_pos)
open Twist.Row

variable {V E : Type} [Fintype V] [Fintype E]
  (R : Rotor V E) (P : Site → V)

/-- With the field removed, the extra site couplings do not change the angular integral. -/
theorem erased (p : XY.Charge V) :
    (Trail.erase R).read p = XY.fourier R.base.charge (R.base.weaken 1) p := by
  have he : XY.angleWeight (FixedCenter.Large.Plane.charge R.u R.v) (Trail.erase R).rate 1 =
      XY.angleWeight R.base.charge R.base.coupling 1 := by
    funext σ
    rw [XY.angleWeight,XY.angleWeight,Fintype.sum_sum_type]
    simp only [Rotor.rate,Trail.erase,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero,add_zero]
    rfl
  change XY.fourier (FixedCenter.Large.Plane.charge R.u R.v) (Trail.erase R).rate p = _
  rw [NonGaussian.Bridge.Graph.weaken_one,XY.fourier_eq,XY.fourier_eq,
    XY.angleAverage,XY.angleAverage,XY.partition,XY.partition,he]

theorem value_eq (X Y : List Site) :
    Component.value (Trail.erase R) (X.map P) (Y.map P) [] [] =
      (State.ofGraph R.base 1 P).read (doubles X Y) := by
  rw [Component.value,erased,labels_nil,mul_one,mul_one]
  simp only [State.ofGraph,doubles,map_pow,map_div,relabel_labels,div_pow]

theorem source_eq (X Y : List Site) (z : Site) :
    source (z::X) Y z z = doubles X Y := by
  simp only [source,doubles,sq,labels_cons]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem comparison {δ : ℝ} {A : Finset Site} {X Y : List Site} {z : Site}
    (h : Retain.Weak.Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) A δ)
    (hz : z ∈ X) (hm : ((X.length + Y.length : ℕ):ℝ) + 1 ≤ δ⁻¹)
    (hx : ∀ x ∈ X++Y, x ∈ A) :
    Component.value (Trail.erase R) (X.map P) (Y.map P) [] [] ≤
      NonGaussian.Dipole.corr (XY.freeState betaChi) (doubles X Y) + δ := by
  have hz' := hx z (List.mem_append_left _ hz)
  rw [value_eq,← source_eq X Y z]
  apply h.source _ _ _ _ _ hz' _ hz'
  · rw [List.length_cons,show X.length + 1 + Y.length = X.length + Y.length + 1 by omega,
      Nat.cast_add,Nat.cast_one]
    exact hm
  · intro x he
    rcases List.mem_cons.mp (show x ∈ z::(X++Y) from he) with rfl|h'
    · exact hz'
    · exact hx _ h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle
