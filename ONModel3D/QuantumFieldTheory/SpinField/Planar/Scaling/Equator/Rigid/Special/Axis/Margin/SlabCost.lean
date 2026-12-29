module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabMesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTraceReal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The pinned lattice readings approximate the actual time-zero vector on the original coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open scoped ContDiff Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {q : ℝ} {M : MomentFamily 2} {ψ : Plane → ℝ}

theorem slab_sample_cost
    (r : Recovery.Plane.Realization ρ ν.toMeasure Q π G
      (fun j => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a j)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ t > (0 : ℝ), line Q t ≤ line Q 1 * t ^ (-q))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {Y : Recovery.Plane.space Q}
    (hY : Tendsto (fun n => fieldLeg hm (slabTest n hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      Integrable (fun ξ => (Trace.sample S (probeUnit ν S p) (a j) (slabTest n hψ hc) true
        (π j ξ) - X (G ξ)) ^ 2) ρ ∧
      (∫ ξ, (Trace.sample S (probeUnit ν S p) (a j) (slabTest n hψ hc) true
        (π j ξ) - X (G ξ)) ^ 2 ∂ρ) ≤ ε := by
  let z := probeUnit ν S p
  let F (n : ℕ) := slabTest n hψ hc
  let U (n : ℕ) (ξ : Ξ) : ℝ := G ξ (componentTest 0 (F n))
  let V := Recovery.Plane.Embedding.pull r.field
  have hRead (n : ℕ) : ⇑(V (fieldLeg hm (F n))) =ᵐ[ρ] fun ξ => (U n ξ : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ r.field).trans
      (r.field.quasiMeasurePreserving.ae_eq_comp (fieldLeg_apply hm (F n)))
  have hReal : ⇑(V Y.val) =ᵐ[ρ] fun ξ => (X (G ξ) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ r.field).trans (r.field.quasiMeasurePreserving.ae_eq_comp hX)
  have hre {u : Lp ℂ 2 ρ} {v : Ξ → ℝ}
      (h : ⇑u =ᵐ[ρ] fun ξ => (v ξ : ℂ)) : MemLp v 2 ρ := by
    refine (Lp.memLp u).re.ae_eq ?_
    filter_upwards [h] with ξ hξ
    change Complex.re (u ξ) = v ξ
    rw [hξ, Complex.ofReal_re]
  have hClose : Tendsto (fun n => ∫ ξ, (U n ξ - X (G ξ)) ^ 2 ∂ρ) atTop (𝓝 0) := by
    have ht := (tendsto_iff_dist_tendsto_zero.mp hY).pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
    refine ht.congr fun n => ?_
    rw [← V.dist_map]
    exact Recovery.Plane.Embedding.Local.cost (hRead n) hReal
  have hsmall : 0 < ε / 9 := by positivity
  have hpin := Trace.pin_cost hν hS hp ha hl hQ hq h₂ hy hd hψ hc hsmall
  filter_upwards [hpin, hClose.eventually_lt_const hsmall] with n hn hclose
  have hmesh := slab_mesh_tendsto r hν hS hp ha hl (F n)
  filter_upwards [hn, hmesh.eventually_lt_const hsmall, ha.eventually_le_const zero_lt_one]
    with j hj hmesh ha'
  let s (b : Bool) := Trace.sample S z (a j) (F n) b
  have hs (b : Bool) : MemLp (s b ∘ π j) 2 ρ :=
    (Trace.sample_memLp ν hS ha' z (F n) b).comp_measurePreserving (r.mesh j)
  have hpf : (∫ ξ, (s true (π j ξ) - s false (π j ξ)) ^ 2 ∂ρ) < ε / 9 :=
    (Recovery.Plane.Embedding.Local.sample_gap (r.mesh j)
      (Trace.measurable_sample hS z (a j) (F n) true)
      (Trace.measurable_sample hS z (a j) (F n) false)).trans_lt hj
  have hmf : (∫ ξ, (s false (π j ξ) - U n ξ) ^ 2 ∂ρ) < ε / 9 := by
    simpa only [s, F, U, z, Trace.sample_false] using hmesh
  refine ⟨((hs true).sub (hre hReal)).integrable_sq, ?_⟩
  refine (Recovery.Strong.Coupling.chain (hs true) (hs false) (hre (hRead n)) (hre hReal)).trans ?_
  simp only [Function.comp_apply]
  linarith only [hpf, hmf, hclose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
