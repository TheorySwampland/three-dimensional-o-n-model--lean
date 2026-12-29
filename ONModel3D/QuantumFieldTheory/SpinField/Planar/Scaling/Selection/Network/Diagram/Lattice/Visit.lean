module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh

/-! Every fixed marked radius along a realizing mesh returns to the same
dilation-invariant law. The finitely many radii of the diagram share one
eventual threshold for lattice estimates prescribed near that law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice.Visit

open Critical Filter MeasureTheory NonGaussian
open Critical.Interaction (Scales)
open Equator.Rigid (Measured)
open Eliminate (sampleMesh sampleMesh_val)
open scoped Topology

variable {s : Shape} {B : ℕ} {a : ℕ → Spacing}

theorem mark_atTop (ha : Vanishing a) (hB : 0 < B) (x : Data s) (i : Branch s) (k : ℕ) :
    Tendsto (fun n => B^k * start B (a n) x i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [(start_atTop (x := x) ha hB i).eventually_ge_atTop M] with n hn
  refine hn.trans ?_
  simpa only [one_mul] using
    Nat.mul_le_mul_right (start B (a n) x i) (show 1 ≤ B^k from Nat.pow_pos hB)

theorem mark_limit (ha : Vanishing a) (hB : 0 < B) (x : Data s) (i : Branch s) (k : ℕ) :
    Tendsto (fun n => (a n).val * (↑(B^k * start B (a n) x i) : ℝ)) atTop
      (𝓝 (((B : ℝ)^k) * size B x (first i))) := by
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_left_comm ((B : ℝ)^k)] using
    (start_limit (x := x) ha hB i).const_mul ((B : ℝ)^k)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hB : 0 < B) (x : Data s) (R : Spacing)

include hν hS hp ha hl hB

/-- Dilation invariance suffices for the return at each fixed marked scale. -/
theorem of_scales {Δ : ℝ} (hscale : Scales Q Δ) (i : Branch s) (k : ℕ) :
    Tendsto (fun n => law ν S (probeUnit ν S p)
      (sampleMesh R (B^k * start B (a n) x i))) atTop (𝓝 Q) := by
  let m (n : ℕ) := B^k * start B (a n) x i
  let d := ((B : ℝ)^k) * size B x (first i)
  have hbr : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hd : 0 < d := mul_pos (pow_pos hbr _) (positive hbr x (first i))
  let c : Spacing := ⟨R.val/d, div_pos R.property hd⟩
  let u (n : ℕ) : Spacing :=
    ⟨(sampleMesh R (m n)).val / (a n).val, div_pos (sampleMesh R (m n)).property (a n).property⟩
  have hm : Tendsto m atTop atTop := mark_atTop ha hB x i k
  have hu : Tendsto u atTop (𝓝 c) := by
    apply tendsto_subtype_rng.mpr
    refine ((tendsto_const_nhds (x := R.val)).div (mark_limit ha hB x i k) hd.ne').congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    change R.val / ((a n).val * (m n : ℝ)) = (sampleMesh R (m n)).val / (a n).val
    rw [sampleMesh_val R hn, div_div, mul_comm (m n : ℝ)]
  have ht := (Equator.Orbit.moving_mesh hν hS hp ha hl hu).1
  rw [Equator.Orbit.act_eq_of_scales hν hS hp (show Q ∈ clusterLaws ν S p from ⟨a, ha, hl⟩)
    hscale c] at ht
  refine ht.congr fun n => congrArg (law ν S (probeUnit ν S p)) (Subtype.ext ?_)
  exact div_mul_cancel₀ _ (a n).property.ne'

include hw

/-- The measurement hypothesis makes each actual cluster law dilation invariant. -/
theorem limit (i : Branch s) (k : ℕ) :
    Tendsto (fun n => law ν S (probeUnit ν S p)
      (sampleMesh R (B^k * start B (a n) x i))) atTop (𝓝 Q) :=
  of_scales hν hS hp ha hl hB x R (hw.primary hν hS hp ⟨a, ha, hl⟩).2.1 i k

/-- A lattice estimate valid near the fixed law eventually holds at every
marked radius and every leg radius of the same finite diagram. -/
theorem eventually {U : Set (FieldLaw 2)} (hU : U ∈ 𝓝 Q)
    {P : ℕ → Prop}
    (hP : ∀ᶠ m in atTop, law ν S (probeUnit ν S p) (sampleMesh R m) ∈ U → P m) :
    ∀ᶠ n in atTop, ∀ i : Branch s, ∀ k ≤ extra i, P (B^k * start B (a n) x i) := by
  refine eventually_all.mpr fun i => ?_
  have ht : ∀ᶠ n in atTop, ∀ k : Fin (extra i+1), P (B^k.val * start B (a n) x i) := by
    refine eventually_all.mpr fun k => ?_
    filter_upwards [(mark_atTop ha hB x i k.val).eventually hP,
      (limit hν hS hp hw ha hl hB x R i k.val).eventually hU] with n hn hn'
    exact hn hn'
  exact ht.mono fun n hn k hk => hn ⟨k, Nat.lt_succ_of_le hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice.Visit
end
