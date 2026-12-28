module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Continuous
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity

/-! A recurrence test on the original heat sums. For each tolerance
one finite list of positive integer multipliers must suffice at all
late radii. There is no uniform bound on the required multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical Critical.Interaction Collision NonGaussian Orbit Filter
open scoped Topology

def multiple (m n : ℕ) : ℕ := (m + 1) * (n + 1) - 1

theorem mesh_multiple (m n : ℕ) :
    mesh (multiple m n) = Dilation.mesh (mesh m) (mesh n) := by
  have h : 0 < (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  apply Subtype.ext
  simp [Dilation.mesh, mesh, multiple, reciprocal, Nat.sub_add_cancel h, mul_comm]

theorem tendsto_multiple (m : ℕ) : Tendsto (multiple m) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ multiple m n by rw [multiple, Nat.succ_mul]; omega) tendsto_id

namespace Trial

def Sparse (t : Trial) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : Finset ℕ,
    ∀ᶠ n in atTop, ∃ m ∈ M, (t.band (multiple m n)).heat < ε

variable {ν : State} {S : LatticeFamily} {p : RealTest} {A : FieldLaw 2 → ℝ}
    {t : Trial} {Q : FieldLaw 2} {k : ℕ → ℕ}

theorem Tracks.multiplier (h : t.Tracks ν S p A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (hk : Tendsto k atTop atTop) (hl : Tendsto (sample ν S p ∘ k) atTop (𝓝 Q))
    (m : ℕ) :
    Tendsto (fun j => (t.band (multiple m (k j))).heat) atTop
      (𝓝 (A (timeAct p (-Real.log (mesh m).val) Q))) := by
  apply h _ _ ((tendsto_multiple m).comp hk)
  have hv : Vanishing (mesh ∘ k) := vanishing.comp hk
  simpa only [Function.comp_def, timeAct, Selection.Speed.spacing_neg_log, sample,
    mesh_multiple] using! (fixed_mesh hν hS hp hv hl (mesh m)).1

theorem Tracks.small (h : t.Tracks ν S p A) (hs : t.Sparse)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, A (timeAct p u Q) ≤ ε := by
  obtain ⟨k, hk, hl⟩ := realizes hν hS hp hQ
  obtain ⟨M, hM⟩ := hs ε hε
  by_contra! hz
  have ht : ∀ᶠ j in atTop, ∀ m ∈ M, ε < (t.band (multiple m (k j))).heat :=
    (eventually_all_finset M).mpr fun m _ =>
      (h.multiplier hν hS hp hk hl m).eventually_const_lt (hz _)
  obtain ⟨j, hj, m, hm, he⟩ := (ht.and (hk.eventually hM)).exists
  exact he.not_ge (hj m hm).le

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
