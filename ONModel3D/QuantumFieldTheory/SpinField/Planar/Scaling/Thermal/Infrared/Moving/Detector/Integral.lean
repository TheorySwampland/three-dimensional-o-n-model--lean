module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Combine two real exterior magnetic words into the centered observation.
The Kelvin formula also supplies integrability before the two colors are added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector

open Filter
open scoped Topology InnerProductSpace

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress (magneticExtension)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block kelvin)
open Stress.Shear.Net.Window (radial radial_eq mass invert_mass)
open Stress.Insertion.Radial (state flow)
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain vacuum)
open Correlation (Plane density inverted charge windows)

variable {K : Kernel 2} {Δ : ℝ}

def pair (l : Fin 2) : Block :=
  ⟨2,![l,l],![Correlation.outer.1, Correlation.outer.2]⟩

theorem remote (l : Fin 2) : Remote (pair l) := by
  constructor
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact (Correlation.bump_at 12).hasCompactSupport
    · exact (Correlation.bump_at 16).hasCompactSupport
  intro i x hx
  change Fin 2 at i
  change 1 < ‖x‖
  fin_cases i
  · linarith only [(Correlation.bump_range (by norm_num : (0:ℝ) ≤ 12) (x := x) hx).1]
  · linarith only [(Correlation.bump_range (by norm_num : (0:ℝ) ≤ 16) (x := x) hx).1]

theorem exterior (l : Fin 2) : Stress.Shear.Net.Window.Exterior (pair l) := by
  refine ⟨(remote l).compact,fun i x hx => lt_of_lt_of_le ((remote l).far i hx) ?_,?_⟩
  · rw [← interaction_radius]
    exact Collision.norm_le_radius x
  intro i j hij
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact windows.outer.disjoint
  · exact windows.outer.disjoint.symm
  · exact (hij rfl).elim

def integrand (V : Magnetic K Δ) (l : Fin 2) (u : Plane) :=
  density Correlation.outer u * (Infrared.Pair.prefactor Δ u *
    ⟪V,state (magneticExtension K) Δ ![l,l] (inverted u)⟫_ℝ)

private theorem pull (V : Magnetic K Δ) (l : Fin 2) :
    Stress.Shear.Net.Packet.Pull (fun x => mass (kelvin Δ ∘ (pair l).f) x *
      ⟪V,state (magneticExtension K) Δ (pair l).l x⟫_ℝ) (integrand V l) := by
  unfold Stress.Shear.Net.Packet.Pull
  filter_upwards [Stress.Shear.Net.Packet.ae_away 2] with y hy
  have he := invert_mass Δ (exterior l).good hy
  have hm : mass (pair l).f y = density Correlation.outer y := by
    change (∏ i : Fin 2, (pair l).f i (y i)) = _
    rw [Fin.prod_univ_two]
    rfl
  change density Correlation.outer y * (Infrared.Pair.prefactor Δ y *
    ⟪V,state (magneticExtension K) Δ (pair l).l (UniqueCFT.Kelvin.positions y)⟫_ℝ) =
      _ * (_ * _)
  rw [← mul_assoc |(UniqueCFT.Kelvin.differential y).det|,he,hm]
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

theorem integral (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (V : Magnetic K Δ) (l : Fin 2) :
    Integrable (integrand V l) ∧
      ∫ u, integrand V l u = ⟪V,radial K Δ ((pair l).invert Δ)⟫_ℝ := by
  have hv := (exterior l).valid Δ
  constructor
  · apply (pull V l).integrable
    have h := (innerSL ℝ V).integrable_comp
      (Stress.Multiple.Expansion.Window.integrable hc (pair l).l hv)
    simpa only [Function.comp_def,innerSL_apply_apply,real_inner_smul_right] using! h
  rw [radial_eq hc hv, Stress.Multiple.Expansion.Window.inner_window hc _ hv]
  exact (pull V l).integral

theorem window (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {V : Magnetic K Δ} (hV : ⟪V,vacuum K Δ⟫_ℝ = 0) :
    Wedge.window K Δ V =
      (⟪V,radial K Δ ((pair 0).invert Δ)⟫_ℝ +
       ⟪V,radial K Δ ((pair 1).invert Δ)⟫_ℝ) / 2 := by
  obtain ⟨h₀,e₀⟩ := integral hc V 0
  obtain ⟨h₁,e₁⟩ := integral hc V 1
  rw [← e₀,← e₁,← integral_add h₀ h₁,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [charge,plain,inner_sub_right,real_inner_smul_right,hV,inner_add_right,integrand]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector
end
