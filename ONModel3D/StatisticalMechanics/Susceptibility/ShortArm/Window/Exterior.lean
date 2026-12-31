module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Definition
public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! The field from the exterior spins lives on the last layer of the box.
Each of its coordinates is bounded by the sum of at most six bond strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window

open ExternalField (Profile axial)
open Directional (adjacent card_adjacent mem_adjacent)
open PhaseDiagram.Decay.Radial (rad mem_box_iff rad_add_step_le rad_sub_step_le)

variable {N : ℕ+}

def exterior (β : ℝ) (Λ : Finset Site) (τ : SpinConfiguration N) : Profile N :=
  fun x k => if x ∈ Λ then β * ∑ y ∈ adjacent x \ Λ, (τ y).val k else 0

def profile (β : ℝ) (j : Fin N) (h : ℝ) (Λ : Finset Site) (τ : SpinConfiguration N) :
    Profile N := axial j h + exterior β Λ τ

theorem profile_le {β : ℝ} (hβ : 0 ≤ β) (j : Fin N) (h : ℝ) (r : ℕ)
    (τ : SpinConfiguration N) (x : Site) (hx : x ∈ box r) (k : Fin N) :
    |profile β j h (box r) τ x k - axial j h x k| ≤ 6 * β := by
  simp only [profile, Pi.add_apply, add_sub_cancel_left, exterior, hx, ite_true, abs_mul,
    abs_of_nonneg hβ]
  rw [mul_comm (6 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have hc : (adjacent x \ box r).card ≤ 6 :=
    (Finset.card_le_card Finset.sdiff_subset).trans (card_adjacent x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun y _ => ExternalField.Decay.abs_coord_le y k τ).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

theorem profile_inner (β : ℝ) (j : Fin N) (h : ℝ) (r : ℕ)
    (τ : SpinConfiguration N) (x : Site) (hx : x ∈ box r) (hr : rad x < r) :
    profile β j h (box r) τ x = axial j h x := by
  have hs : adjacent x ⊆ box r := by
    intro y hy
    apply mem_box_iff.mpr
    obtain ⟨i, rfl | rfl⟩ := mem_adjacent.mp hy
    · exact (rad_add_step_le x i).trans hr
    · exact (rad_sub_step_le x i).trans hr
  funext i
  simp [profile, exterior, hx, Finset.sdiff_eq_empty_iff_subset.mpr hs]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window
end
