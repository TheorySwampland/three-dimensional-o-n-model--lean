module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Strong realization of compact upper preparations in the original
physical vacuum representation. The normalization constant and the
coupling are common to all the windows, even when their supports meet
the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config reflect)
open Equator.Loop.Time.Light
open Planar.Recovery.Plane (Realization project reflected_complex mirror_preserving future)
open Planar.Recovery.Plane.Embedding (physical j j_realize)
open Collision (UnitFn adjust)
open QFTInfra.Foundation (Point)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Config} {Q : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : UnitFn} {a : ℕ → Spacing}
    {Δ A : ℝ} {c : Spacing} {H : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

theorem vector (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter Index) ≤ mesh U)
    (ht : HasFieldLimit atTop (fun i => law ν S (adjust c z) (a i)) (Q.map fun w => c.val • w))
    (hc : Stress.UnitCovariance (Q.map fun w => c.val • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c.val • w))
    (hd : Δ ∈ Set.Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A) (h : Upper (3-Δ) A H)
    (hk : HasCompactSupport H) (hX : DensityReads hc (future.indicator H) X)
    (hm : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure) :
    Ultra.vector V (Quantum.state (fun i => Mesh.sample (adjust c z) (a i) H)) =
      physical r hν hS ha hl hn hu hv (fieldSource hm) := by
  let w := adjust c z
  have hf := hX.measurable_future hd h
  have hp : 0 < ‖project Q (lift hm)‖ := by
    have h₁ := one_le_project hν hS ha hl hn hm hf ((Lp.memLp X).integrable (by simp))
      (hX.integral_zero hr)
    exact zero_lt_one.trans_le (le_of_sq_le_sq (by rwa [one_pow]) (norm_nonneg _))
  have h₁ := pull_limit r hk hm (Laplace.strong r hν hS ht hc hr hd hA h hk hX hm)
  refine realize r hν hS ha hl hn hu hv hk (lift hm) hp h₁ ?_
  let r' := reflected r hν hS hl
  have h₂ := pull_limit r' hk hm (Laplace.strong r' hν hS ht hc hr hd hA h hk hX hm)
  have he : Tendsto (fun i =>
      ⟪Planar.Recovery.Plane.Embedding.pull ((preserving hν).comp (r.mesh i)) (input w (a i) ν hk),
       Planar.Recovery.Plane.Embedding.pull (r.mesh i) (input w (a i) ν hk)⟫)
      atTop (𝓝 ⟪Planar.Recovery.Plane.Embedding.pull ((mirror_preserving hν hS hl).comp r.field) (lift hm),
        Planar.Recovery.Plane.Embedding.pull r.field (lift hm)⟫) := h₂.inner (𝕜 := ℂ) h₁
  rw [pull_comp r.field (mirror_preserving hν hS hl),LinearIsometry.inner_map_map] at he
  have hmem := lift_future hm (Real.continuous_exp.comp_aestronglyMeasurable hf)
  have hi : ⟪Planar.Recovery.Plane.Embedding.pull (mirror_preserving hν hS hl) (lift hm),lift hm⟫ =
      ⟪project Q (lift hm),project Q (lift hm)⟫ :=
    reflected_complex hν hS ha hl hn hmem hmem
  rw [hi] at he
  have hh := ((RCLike.continuous_re.tendsto _).comp he).sqrt
  rw [← norm_eq_sqrt_re_inner (𝕜 := ℂ) (project Q (lift hm))] at hh
  refine hh.congr fun i => ?_
  dsimp only [Function.comp_apply]
  rw [pull_comp (r.mesh i) (preserving hν),LinearIsometry.inner_map_map]
  exact (norm_inner hν w (a i) hk).symm

theorem samples (r : Realization ρ ν.toMeasure Q π G
      (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hd : Scales Q Δ) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) :
    ∃ c : Spacing, Level.Strong.Samples (Sphere.calibrate hν hS hp ⟨a,ha,hl⟩ hd).2.1
      (Plane.realize hν hv (ht.mono_left hu)) (j r hν hS ha hl hn hu hv ht he)
      (adjust c (probeUnit ν S p)) a := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hq := hg.unit hν hS hp ⟨a,ha,hl⟩
  have hh := Sphere.calibrate hν hS hp ⟨a,ha,hl⟩ hd
  refine ⟨Rigid.normalizer Q hq,?_⟩
  intro A H X hA h hk hX hm
  rw [j_realize]
  exact vector r hν hS ha hl hn hu hv (Rigid.normalized_limit hν hS hp ha hl hq)
    hh.2.1 hh.2.2 hh.1 hA.le h hk hX hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
