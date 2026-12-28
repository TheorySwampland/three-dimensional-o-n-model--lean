module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Positive
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Positive

/-! The dyadic scale of a field reading is two steps finer than
the reflecting radius. The unit correction requires only the
ordinary history of the marked field itself. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Collision Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Return (Schedule rowUnit mesh_step)
open Collision.Fusion (step A near far mass mass_pos weight_window window_estimate M Window)
open Decay.Flat (mesh)

variable {D c α ρ C : ℝ} {s : Schedule D} {E : Set ℕ}

def Reflected (α ρ C : ℝ) : Prop :=
  ∃ b > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ (β : Band) (j : ℕ), Wide α ρ C β i j →
    ∀ w, Window (2^i) w → b * A (XY.freeState β) (2^j)^2 ≤ M (XY.freeState β) (2^i) (2^j) w

theorem WidePairs.to_square (h : WidePairs s E α ρ C) (hc : 0 < c) (hd : Axis s E c)
    (hl : Reflected α ρ C) : ∃ ε > (0:ℝ), Square s E ε := by
  obtain ⟨b,hb,hw⟩ := hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  have hp := pointDecayConstant_pos
  have hm := mass_pos
  refine ⟨b * (c / pointDecayConstant)^2 / mass^4, by positivity,fun d hd' => ?_⟩
  filter_upwards [h d hd',hd,s.grows.eventually_ge_atTop (N+d+2)] with k hk hβ hk' he he'
  let i := s.u k - 2 - d
  let β := s.b k
  have ha : i + d + 2 = s.u k := by unfold i; omega
  have hj : i + d = s.u k - 2 := by omega
  have hv := hN i (by omega) β (i+d) (hj.symm ▸ hk he he')
  let S : LatticeFamily := latticeField (fun _ => ⟨1, zero_lt_one⟩)
  have hS : IsRawField S := isLatticeField _
  have ht : law (XY.freeState β) S (rowUnit β) (step (i+d)) = s.field k := by
    change _ = (XY.freeState β).map (latticeField (rowUnit β) (mesh (s.u k)))
    rw [← ha,← (lattice_scaled hS (rowUnit β)).eq_latticeField,mesh_step]
    rfl
  rw [← ht]
  have hu : c * A (XY.freeState β) (2^(i+d+2)) ≤ g β (i+d+2) := ha.symm ▸ hβ he
  exact window_estimate hS hb (div_pos hc hp) (row_unit hu) (hv _ (weight_window (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
