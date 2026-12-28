module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Table

/-! At bounded graph complexity the last observations can be assembled
by a fixed analytic operator, including signed integrations and inversion
of a fixed finite template. The comparison before assembly is on each
ordinary word, uniformly over its positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Selection.Path Restriction
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : FormalMultilinearSeries ℝ E V} {v : FormalMultilinearSeries ℝ ℝ E}
  {u : ℕ → FormalMultilinearSeries ℝ ℝ E} {m : ℕ}

theorem assemble [CompleteSpace V] (hp : 0 < p.radius)
    (hu : ∀ i ≤ m, Tendsto (fun j => (u j).coeff i) atTop (𝓝 (v.coeff i))) :
    Tendsto (fun j => (substitute p (origin v) (u j)).coeff m) atTop
      (𝓝 ((substitute p (origin v) v).coeff m)) := by
  have he (q : FormalMultilinearSeries ℝ ℝ E) : q.coeff 0 = origin q :=
    congrArg (q 0) (Subsingleton.elim _ _)
  have ht := hu 0 (Nat.zero_le _)
  simp only [he] at ht
  unfold substitute
  apply continuous_comp
  · intro i _
    rw [sub_self]
    exact (p.analyticAt_changeOrigin hp i).continuousAt.tendsto.comp
      (tendsto_sub_nhds_zero_iff.mpr ht)
  intro i hi
  rcases i with _ | i
  · simp only [FormalMultilinearSeries.coeff, centered_zero, _root_.zero_apply]
    exact tendsto_const_nhds
  simp only [centered, FormalMultilinearSeries.coeff, Nat.succ_ne_zero, ite_false]
  exact hu _ hi

/-- The leg series are expressed in units of their leading amplitudes.
The second moments are compared with one and the numerator with the
true word in these same units. The number of legs may depend on the
complexity and the requested degree. -/
def Calibrated (m : ℕ) (x : ℕ → V) (z : V) : Prop :=
  ∃ (E Ω : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (P : Ω → E →L[ℝ] ℝ) (C : ℝ) (n : ℕ) (leg : Fin n → ℕ × Ω → PowerSeries ℝ)
    (u : ℕ → FormalMultilinearSeries ℝ ℝ E) (v : FormalMultilinearSeries ℝ ℝ E)
    (p : FormalMultilinearSeries ℝ E V),
    Norming P C ∧ 0 < p.radius ∧
    (∀ i, ∀ᶠ y in atTop ×ˢ ⊤, 0 ≤ PowerSeries.coeff 0 (leg i y)) ∧
    (∀ i, UnitLimit (atTop ×ˢ ⊤) m (fun y => leg i y ^ 2)) ∧
    Matches (atTop ×ˢ (⊤ : Filter Ω)) m
      (fun y => (∏ i, leg i y) * signal P (u y.1) y.2) (fun y => signal P v y.2) ∧
    (∀ᶠ j in atTop, x j = (substitute p (origin v) (u j)).coeff m) ∧
    z = (substitute p (origin v) v).coeff m

theorem Calibrated.limit [CompleteSpace V] {x : ℕ → V} {z : V}
    (h : Calibrated m x z) : Tendsto x atTop (𝓝 z) := by
  obtain ⟨E, Ω, _, _, P, C, n, leg, u, v, p, hP, hp, h₁, h₂, h₃, h₄, rfl⟩ := h
  exact (assemble hp (hP.word h₁ h₂ h₃)).congr' (h₄.mono fun _ he => he.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
