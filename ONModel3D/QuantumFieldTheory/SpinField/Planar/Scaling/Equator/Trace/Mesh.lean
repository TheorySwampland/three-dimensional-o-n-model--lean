module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Vanishes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
import Mathlib.Analysis.SpecificLimits.Basic

/-! A heat measurement along positive integer radii. No choice of
a limiting magnetic field enters the finite-mesh test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical Critical.Interaction Collision NonGaussian Filter
open Selection.Observation (rate)
open scoped Topology

def mesh (n : ℕ) := reciprocal (n+1) (Nat.succ_pos n)

theorem vanishing : Vanishing mesh :=
  vanishing_reciprocal (r := Nat.succ) (fun _ _ h => Nat.succ_lt_succ h) Nat.succ_pos

def sample (ν : State) (S : LatticeFamily) (p : RealTest) (n : ℕ) :=
  law ν S (probeUnit ν S p) (mesh n)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {A : FieldLaw 2 → ℝ} {t : Trial}

theorem realizes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (sample ν S p ∘ k) atTop (𝓝 Q) := by
  obtain ⟨n, hn, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hQ
  refine ⟨fun j => n j - 1, tendsto_atTop.2 fun b => ?_, hl.congr fun j => ?_⟩
  · filter_upwards [ht.eventually_ge_atTop (b+1)] with j hj
    omega
  · apply congrArg (law ν S (probeUnit ν S p))
    apply Subtype.ext
    simp only [mesh, reciprocal, Nat.sub_add_cancel (hn j)]

namespace Trial

/-- Along any converging measurement sequence the heat sum identifies
the scalar reading of the limit. The readings may depend on the limit. -/
def Tracks (t : Trial) (ν : State) (S : LatticeFamily) (p : RealTest)
    (A : FieldLaw 2 → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (Q : FieldLaw 2), Tendsto k atTop atTop →
    Tendsto (sample ν S p ∘ k) atTop (𝓝 Q) →
    Tendsto (fun j => (t.band (k j)).heat) atTop (𝓝 (A Q))

theorem Tests.measured (h : t.Tests ν S p mesh)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hh : Tendsto (fun j => (t.band j).heat) atTop (𝓝 0)) :
    Rigid.Measured ν S p :=
  h.vanishes hν hS hp vanishing tendsto_id hh

theorem Tracks.nonneg (h : t.Tracks ν S p A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : 0 ≤ A Q := by
  obtain ⟨k, hk, hl⟩ := realizes hν hS hp hQ
  exact ge_of_tendsto (h k Q hk hl) (.of_forall fun _ => Band.heat_nonneg _)

theorem Tracks.primary (h : t.Tracks ν S p A) (hw : t.Tests ν S p mesh)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hz : A Q = 0) :
    -rate Q p = Law.dimension p Q ∧ Scales Q (Law.dimension p Q) ∧
      Conformal (Magnetic.kernel Q) (Law.dimension p Q) := by
  obtain ⟨k, hk, hl⟩ := realizes hν hS hp hQ
  have hv : Vanishing (mesh ∘ k) := vanishing.comp hk
  have hh := h k Q hk hl
  rw [hz] at hh
  exact Rigid.primary_on_mesh hν hS hp hv hl (hw.vanishes hν hS hp vanishing hk hh)

theorem Tracks.fixed (h : t.Tracks ν S p A) (hw : t.Tests ν S p mesh)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hz : A Q = 0) (u : ℝ) :
    Orbit.timeAct p u Q = Q :=
  (Orbit.fixed_iff_scales hν hS hp hQ).mpr ⟨_, (h.primary hw hν hS hp hQ hz).2.1⟩ u

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
