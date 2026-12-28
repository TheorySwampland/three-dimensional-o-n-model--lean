module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Ghost
public import ONModel3D.StatisticalMechanics.Susceptibility.Leg.Gradient
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Tilt

/-! A gradient on the original graph agrees with a phase applied
only to the field edges. The extra vertex is eliminated by rotating
all spins by its inverse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open MeasureTheory StatisticalMechanics PhaseDiagram XY XY.Current Susceptibility
open FixedCenter.Large.Plane (tablePartition tableWeight charge shifted)
open FixedCenter.Five.Angular (character)
open Susceptibility.Average

variable {V E : Type} [Fintype V] [Fintype E]

theorem total_gradient (G : NonGaussian.Bridge.Graph V E) (A b : E → ℝ)
    (φ : V → ℝ) (x : V) :
    total G.charge A (b + Leg.gradient G.left G.right φ) 1 = total G.charge A b 1 := by
  have hd : direction G.charge = character G.left G.right :=
    funext fun a => G.direction_eq a
  unfold total
  rw [hd]
  refine (hasSum_sector _ _ _).unique ((hasSum_sector _ _ _).congr_fun fun m => ?_)
  unfold sector
  split
  · rename_i hm
    have hp : Leg.pair x x * monomial (character G.left G.right) m = 1 := by
      simpa only [Leg.pair,div_self'] using hm
    have h := Leg.conservation hp φ
    rw [sub_self] at h
    have he (a : Arrow E) :
        FixedCenter.Five.Angular.bias (b + Leg.gradient G.left G.right φ) a =
          FixedCenter.Five.Angular.bias b a +
            FixedCenter.Five.Angular.bias (Leg.gradient G.left G.right φ) a := by
      simp only [FixedCenter.Five.Angular.bias,Pi.add_apply]
      split <;> ring
    rw [Leg.weight_bias,Leg.weight_bias A b]
    simp only [he,mul_add,Finset.sum_add_distrib,h,add_zero]
  · rfl

variable (R : Rotor V E) (φ : V → ℝ)

theorem total_relative (b : E ⊕ V → ℝ) :
    total R.graph.charge R.rate b 1 =
      (tablePartition (charge R.u R.v) R.rate b).re := by
  have h := Rotor.relative_preserving V
  rw [total_one,tablePartition,tablePartition,
    ← h.map_eq,integral_map h.aemeasurable
      (FixedCenter.Large.Plane.continuous_tableWeight _ _ _).aestronglyMeasurable]
  simp only [tableWeight,shifted,R.charge_relative]

theorem field_gauge :
    total R.graph.charge R.rate (shift φ) 1 =
      (tablePartition (charge R.u R.v) R.rate (Sum.elim (Leg.gradient R.u R.v φ) 0)).re := by
  let ψ := fun z : Option V => z.elim 0 φ
  have he : shift φ + Leg.gradient R.graph.left R.graph.right ψ =
      Sum.elim (Leg.gradient R.u R.v φ) 0 := by
    funext e
    cases e <;> simp [shift,Leg.gradient,Rotor.graph,ψ]
  rw [← total_gradient R.graph R.rate (shift φ) ψ none, he, total_relative]

theorem gauge_ratio :
    Z R φ 1 / R.Z 1 = Ray.tilt R.u R.v R.J R.f (Leg.gradient R.u R.v φ) := by
  have he : Z R φ 1 = total R.graph.charge R.rate (shift φ) 1 := by
    simp only [Z,ContinuousMap.coe_mk,Rotor.extend_one,NonGaussian.Bridge.Graph.weaken_one]
    rfl
  rw [he,field_gauge,Rotor.Z,R.vacuum_relative,R.weaken_one]
  rfl

theorem gauge_constant (a : ℝ) : Z R (fun _ => a) 1 = R.Z 1 := by
  have h := gauge_ratio R (fun _ => a)
  have h₀ : Leg.gradient R.u R.v (fun _ => a) = 0 := funext fun _ => sub_self _
  have he : Sum.elim (0 : E → ℝ) (0 : V → ℝ) = 0 := by
    funext e
    cases e <;> rfl
  rw [h₀,Ray.tilt,he,FixedCenter.Large.Plane.tablePartition_zero,Complex.ofReal_re,
    div_self (XY.partition_pos _ _ _).ne'] at h
  exact (div_eq_one_iff_eq (R.Z_pos 1).ne').mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
