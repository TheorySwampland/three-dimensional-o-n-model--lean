module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Ready

/-! Move the corrected cutoff to physical space by the global smooth
inverse. The resulting field has exactly the prescribed germs at all
old stress points, in the central box and at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
variable {S : Finset (Point 2)}

def coefficient (S : Finset (Point 2)) (ρ t : ℝ) : Point 2 → ℝ :=
  cutoff S ∘ inverse (t*ρ⁻¹)

def field (S : Finset (Point 2)) (ρ t : ℝ) (y : Point 2) : Point 2 :=
  coefficient S ρ t y • velocity ρ y

theorem inner_fixed (hx : ‖x‖ ≤ 60) (s : ℝ) : total s x = x := by
  simp [total,change,parameter,base_inner hx,Chart.move_zero]

variable (h : Ready ρ t)
include h

theorem Ready.coefficient_smooth (S : Finset (Point 2)) : ContDiff ℝ ∞ (coefficient S ρ t) :=
  (cutoff_smooth S).comp h.close.inverse_smooth

theorem Ready.field_smooth (S : Finset (Point 2)) : ContDiff ℝ ∞ (field S ρ t) :=
  (h.coefficient_smooth S).smul ((special_smooth 2).const_smul ρ⁻¹)

theorem Ready.inner (hx : ‖x‖ ≤ 59) (S : Finset (Point 2)) : field S ρ t x = 0 := by
  have he := h.close.left x
  rw [inner_fixed (by linarith : ‖x‖ ≤ 60)] at he
  rw [field,coefficient,Function.comp_apply,he,inside hx,zero_smul]

theorem Ready.outer (hx : 90 ≤ ‖x‖) (S : Finset (Point 2)) :
    field S ρ t x = velocity ρ x := by
  have he := h.close.left x
  rw [fixed hx] at he
  rw [field,coefficient,Function.comp_apply,he,outside (by linarith : 71 ≤ ‖x‖),one_smul]

theorem Ready.pull (S : Finset (Point 2)) :
    coefficient S ρ t ∘ total (t*ρ⁻¹) = cutoff S := by
  funext y
  rw [Function.comp_apply,coefficient,Function.comp_apply,h.close.left]

theorem Ready.near (hx : x ∈ S) (hr : x ∈ region (Point 2)) :
    field S ρ t =ᶠ[𝓝 (chart ρ t x)] fun y => base x • velocity ρ y := by
  have ht := h.close.inverse_smooth.continuous.tendsto (total (t*ρ⁻¹) x)
  rw [h.close.left,(agreement hr ρ t).self_of_nhds] at ht
  filter_upwards [ht.eventually (near_site hx)] with y hy
  exact congrArg (· • velocity ρ y) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
