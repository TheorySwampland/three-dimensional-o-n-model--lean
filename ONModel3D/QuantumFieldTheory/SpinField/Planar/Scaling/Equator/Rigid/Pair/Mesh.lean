module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! A single test on the positive integer radii suffices at all real
magnetic clusters. There is no selection of a law in the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian ConformalFieldTheory
open Selection.Observation (rate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {X : ℕ → FieldLaw 2}

/-- At the positive integer radii the measured coefficient and all
moment insertions are computed using the same probe normalization. -/
def Measured (ν : State) (S : LatticeFamily) (p : RealTest) : Prop :=
  Lattice.Vanishes (fun n => law ν S (probeUnit ν S p) (reciprocal (n+1) (Nat.succ_pos n))) p

theorem measurement_subseq (hw : Lattice.Vanishes X p)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : Lattice.Vanishes (X ∘ k) p := by
  intro n hn he l
  obtain ⟨x, U, hx, hU, ht⟩ := hw n hn he l
  refine ⟨x, U, hx, hU, ?_⟩
  exact fun f hf hd hu u v h₁ h₂ => (ht f hf hd hu u v h₁ h₂).comp hk

theorem primary_on_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hw : Lattice.Vanishes (fun j => law ν S (probeUnit ν S p) (a j)) p) :
    -rate Q p = Law.dimension p Q ∧ Scales Q (Law.dimension p Q) ∧
      Conformal (Magnetic.kernel Q) (Law.dimension p Q) :=
  primary_of_measurement hν hS hp ⟨a, ha, hl⟩
    (Selection.probe_limit_of_tendsto hν hS hp ha hl) hw

variable (hw : Measured ν S p) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hw hν hS hp hQ

theorem Measured.primary :
    -rate Q p = Law.dimension p Q ∧ Scales Q (Law.dimension p Q) ∧
      Conformal (Magnetic.kernel Q) (Law.dimension p Q) := by
  obtain ⟨n, hn, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hQ
  have ha : Vanishing (fun j => reciprocal (n j) (hn j)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hk : Tendsto (fun j => n j - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [ht.eventually_ge_atTop (b+1)] with j hj
    omega
  refine primary_on_mesh hν hS hp ha hl ?_
  have he : (fun j => reciprocal (n j - 1 + 1) (Nat.succ_pos _)) =
      (fun j => reciprocal (n j) (hn j)) := by
    funext j
    apply Subtype.ext
    simp only [reciprocal, Nat.sub_add_cancel (hn j)]
  simpa only [Function.comp_def, congrFun he] using measurement_subseq hw hk

theorem Measured.fixed (t : ℝ) : Orbit.timeAct p t Q = Q :=
  (Orbit.fixed_iff_scales hν hS hp hQ).mpr ⟨_, (hw.primary hν hS hp hQ).2.1⟩ t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
