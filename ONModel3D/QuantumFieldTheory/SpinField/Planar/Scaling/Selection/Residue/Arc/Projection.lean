module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Contact
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Restrict the contact equations to a weaker table norm. The column
functional is compatible with restriction, so the velocity and the
entire drift equation are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {σ ι X E T V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter σ} {m : ℕ} (R : T →L[ℝ] V)

def Expansion.project (B : Expansion X E T) : Expansion X E V where
  Y := R ∘ B.Y
  f := B.f
  W i := R.comp (B.W i)
  D := B.D

def Sample.project (A : Sample X E T) : Sample X E V where
  toExpansion := A.toExpansion.project R
  secant := A.secant
  H i := R.comp (A.H i)
  L := A.L

variable (P : V →L[ℝ] E)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem Expansion.project_velocity (B : Expansion X E T) :
    (B.project R).velocity P = B.velocity (P.comp R) := by
  funext k
  simp only [project, velocity, euler, Function.comp_apply, map_nsmul, ContinuousLinearMap.comp_apply]

private theorem project_product (W : ℕ → E →L[ℝ] T) (u : ℕ → E) (k : ℕ) :
    coeffApply (fun j => R.comp (W j)) u k = R (coeffApply W u k) := by
  simp only [coeffApply, ContinuousLinearMap.comp_apply, map_sum]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem Expansion.project_table (B : Expansion X E T) (k : ℕ) :
    (B.project R).tableError P k = R (B.tableError (P.comp R) k) := by
  rw [tableError, tableError, project_velocity, map_sub]
  simp only [project, euler, Function.comp_apply, map_nsmul, project_product]

theorem Expansion.project_drift (B : Expansion X E T) (J : X →L[ℝ] E) (k : ℕ) :
    (B.project R).driftError P J k = B.driftError (P.comp R) J k := by
  rw [driftError, driftError, project_velocity]
  rfl

private theorem project_bound {u : σ → T}
    (hu : IsBoundedUnder (· ≤ ·) l (fun s => ‖u s‖)) :
    IsBoundedUnder (· ≤ ·) l (fun s => ‖R (u s)‖) := by
  obtain ⟨M, hM⟩ := hu
  rw [eventually_map] at hM
  exact ⟨‖R‖ * M, eventually_map.mpr (hM.mono fun s hs =>
    (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _)))⟩

theorem Multiplier.project {A : σ → ℕ → X →L[ℝ] T} {B : X →L[ℝ] T}
    (h : Multiplier l m A B) :
    Multiplier l m (fun s j => R.comp (A s j)) (R.comp B) := by
  let L := ContinuousLinearMap.compL ℝ X T V R
  exact ⟨(L.continuous.tendsto _).comp h.constant,
    fun j hj hk => project_bound L (h.bounded j hj hk)⟩

variable {R P} {J : X →L[ℝ] E}

theorem Contact.project {A : σ → Sample X E T} {B : Expansion X E T}
    (h : Contact l m (P.comp R) J A B) :
    Contact l m P J (fun s => (A s).project R) (B.project R) := by
  let L := ContinuousLinearMap.compL ℝ E T V R
  refine ⟨h.stationary, h.drift, fun j hj => (R.continuous.tendsto _).comp (h.table j hj),
    project_bound R h.bounded, fun j hj => (L.continuous.tendsto _).comp (h.response j hj),
    h.feedback, h.zero, h.secant, ?_, h.second, ?_, ?_⟩
  · have he := h.first.project R
    rw [ContinuousLinearMap.comp_zero] at he
    exact he
  · intro k hk
    have he := (R.continuous.tendsto _).comp (h.table_eq k hk)
    rw [map_zero] at he
    simp only [Sample.project, Expansion.project_table, project_product, ← map_sub]
    exact he
  intro k hk
  simp only [Sample.project, Expansion.project_velocity]
  exact h.drift_eq k hk

variable [Fintype ι]

theorem Reads.project {α : ι →₀ ℕ} {Y : ι → (ι →₀ ℕ) → T}
    {g : ι → (ι →₀ ℕ) → E} (h : Reads l (P.comp R) J α Y g) :
    Reads l P J α (fun i β => R (Y i β)) g := by
  intro w hw v hv
  obtain ⟨A, B, hA, hY, hg⟩ := h w hw v hv
  refine ⟨_, _, hA.project, ?_, ?_⟩
  · intro k hk
    rw [Expansion.project_table, ← hY k hk]
    simp only [arc, map_sum, map_smul, map_nsmul]
  intro k hk
  rw [Expansion.project_drift]
  exact hg k hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
