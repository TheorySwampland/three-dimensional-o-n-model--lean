module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Alphabet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Action

/-! Project the tangent alphabet onto equivariant vectors with zero total. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Center

open Network Network.Flow Finset
open Slot (Mass)
open Initial.Orbit (action project)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ}
    (ρ : Group3 →* Equiv.Perm A)

local notation "W" => Mass F u
local notation "E" => (A → W)
local notation "G" => Signed (Fin 2)

def total : E →L[ℝ] W := ∑ a, ContinuousLinearMap.proj a

def evenly : W →L[ℝ] E :=
  ContinuousLinearMap.pi fun _ => (Fintype.card A : ℝ)⁻¹ • ContinuousLinearMap.id ℝ W

def center : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - evenly.comp total).comp (Initial.Orbit.project ρ)

theorem total_apply (D : E) : total D = ∑ a, D a := by
  rw [total,_root_.sum_apply]
  rfl

theorem evenly_apply (T : W) (a : A) : evenly T a = (Fintype.card A : ℝ)⁻¹ • T := rfl

theorem center_apply (D : E) : center ρ D = Initial.Orbit.project ρ D - evenly (total (Initial.Orbit.project ρ D)) := rfl

theorem centered [Nonempty A] (D : E) : ∑ a, center ρ D a = 0 := by
  have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [center_apply]
  simp only [Pi.sub_apply,evenly_apply,sum_sub_distrib,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,total_apply,sub_self]

theorem commute (g : G) (D : E) :
    Initial.Orbit.action ρ g (evenly (total D)) = evenly (total (Initial.Orbit.action ρ g D)) := by
  funext a
  simp only [Initial.Orbit.action_apply,evenly_apply,total_apply,map_smul,← map_sum,
    Equiv.sum_comp (ρ (1,g)) D]

theorem fixed (D : E) : Initial.Orbit.project ρ (center ρ D) = center ρ D := by
  have he (g : G) : Initial.Orbit.action ρ g (center ρ D) = center ρ D := by
    rw [center_apply,map_sub,commute,Initial.Orbit.fixed]
  rw [Initial.Orbit.project_apply]
  simp_rw [he]
  exact Initial.Orbit.mean _

theorem equals {D : E} (h : Initial.Orbit.project ρ D = D) (hs : ∑ a, D a = 0) : center ρ D = D := by
  rw [center_apply,h,total_apply,hs,map_zero,sub_zero]

theorem idempotent [Nonempty A] (D : E) : center ρ (center ρ D) = center ρ D :=
  equals ρ (fixed ρ D) (centered ρ D)

def average : Values n E →L[ℝ] Values n E := Power.diagonal n (Initial.Orbit.project ρ)

def projection : Values n E →L[ℝ] Values n E := Power.diagonal n (center ρ)

def sum : Values n E →L[ℝ] Values n W :=
  ContinuousLinearMap.pi fun j => total.comp (ContinuousLinearMap.proj j)

def background : Values n W →L[ℝ] Values n E :=
  ContinuousLinearMap.pi fun j => evenly.comp (ContinuousLinearMap.proj j)

theorem average_apply (D : Values n E) (j : Index n) : average ρ D j = Initial.Orbit.project ρ (D j) := rfl

theorem projection_apply (D : Values n E) (j : Index n) :
    projection ρ D j = center ρ (D j) := rfl

theorem projected (D : Values n E) (j : Index n) :
    Initial.Orbit.project ρ (projection ρ D j) = projection ρ D j := fixed ρ _

theorem projection_sum [Nonempty A] (D : Values n E) (j : Index n) :
    ∑ a, projection ρ D j a = 0 := centered ρ _

theorem sum_apply (D : Values n E) : sum D = ∑ a, Local.letter D a := by
  funext j
  rw [Finset.sum_apply]
  exact total_apply (D j)

theorem background_apply (T : Values n W) (a : A) :
    Local.letter (background T) a = (Fintype.card A : ℝ)⁻¹ • T := rfl

theorem projection_def (D : Values n E) :
    projection ρ D = average ρ D - background (sum (average ρ D)) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Center
end
