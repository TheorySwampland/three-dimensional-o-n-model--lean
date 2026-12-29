module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Midpoint

/-! The error is uniform in the physical width. Only the initial
time after which the comparison is valid may depend on the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian Filter MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Displacement (InBox cost cost_pos)
open Discrete.Change.Coarse (trajectory)
open Discrete.Common (TensorWindow)
open Discrete (Raw vector)
open Peak.Wall (initial terminal trajectory_local_ratio)
open Shell (mirror)
open Selection.Speed (spacing)

variable {ν : Mesh.Grid.Law} {k : ℕ} {α κ A ξ h t : ℝ}

def plane (ν : Mesh.Grid.Law) (V : ℝ → Raw) (j : Fin 3) (h t : ℝ) :=
  Real.exp t ^ 3 * mirror ν (jump (V t) j (initial h t)) (terminal t)

theorem room (hh : 0 < h) (hu : h ≤ 1/8) (t : ℝ) :
    8 * initial h t ≤ terminal t := by
  have h' : (initial h t:ℝ) ≤ h * terminal t := Nat.floor_le (by positivity)
  exact_mod_cast (show 8 * (initial h t:ℝ) ≤ terminal t by
    linarith only [h',mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (terminal t) : (0:ℝ) ≤ _) ])

private theorem compare {V : ℝ → Raw} {B : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hb : 0 < B) (hh : 0 < h) (hu : h ≤ 1/8) (hr : 0 < initial h t)
    (hw : ∀ i j, InBox ν (initial h t) (fun σ => V t σ i j))
    (hc : ∀ i j, mirror ν (fun σ => V t σ i j) (terminal t / 2) ≤ B / Real.exp t ^ 3)
    (j : Fin 3) :
    |plane ν V j h t - (spacing t).val * initial h t *
      mirror ν (vector (spacing t) (V t) j) (terminal t)| ≤ 6*cost*B*h^2 := by
  have hs := room hh hu t
  have hn : 0 < (terminal t:ℝ) := by exact_mod_cast (show 0 < terminal t by omega)
  have hr' : (initial h t:ℝ) / terminal t ≤ h :=
    (div_le_iff₀ hn).mpr (Nat.floor_le (by positivity))
  have he := jump_error hν hw hr hs hc j
  simp only [plane,vector,Shell.mirror_smul,spacing,Real.exp_neg,inv_inv,
    abs_of_nonneg (by positivity : 0 ≤ Real.exp t ^ 4)]
  rw [show ∀ x : ℝ, (Real.exp t)⁻¹ * initial h t * (Real.exp t ^ 4 * x) =
    Real.exp t ^ 3 * (initial h t * x) by intro x; field_simp,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < Real.exp t ^ 3)]
  have hp := cost_pos
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  calc
    _ = 6*cost*B * ((initial h t:ℝ) / terminal t)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' 2) (by positivity)

theorem estimate (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1/8 → ∀ᶠ t in atTop, ∀ j : Fin 3,
      let V := trajectory ν k hk D α κ A
      |plane ν V j h t - (spacing t).val * initial h t *
        mirror ν (vector (spacing t) (V t) j) (terminal t)| ≤ C*h^2 := by
  obtain ⟨B,hB,hb⟩ := midpoint hν hk D hp hA ht hξ
  have hc := cost_pos
  refine ⟨6*cost*B,by positivity,fun h hh hu => ?_⟩
  filter_upwards [hb,Hole.fraction_bounds hh,trajectory_local_ratio hν hk D hp hA hh]
    with t ht' hl hv
  obtain ⟨r,_,hw,hr,_⟩ := hv
  intro j V
  exact compare (V := V) hν hB hh hu ((by decide : 0 < 2).trans_le hl.1)
    (fun i j => (Discrete.local_entry hw i j).enlarge (by omega)) ht' j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
