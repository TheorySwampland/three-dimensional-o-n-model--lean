module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization

/-! Realize all radial truncations on the same normalized spacing
scale and remove them in physical norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Critical.Interaction Filter MeasureTheory
open Equator.Loop.Time.Light
open NonGaussian (betaChi)
open Planar.Recovery.Plane (Realization future)
open Planar.Recovery.Plane.Embedding (j j_realize)
open QFTInfra.Foundation (Point)
open Strong (trimmed trimmed_upper trimmed_compact compact_sources)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {Δ A : ℝ} {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

theorem source_limit (r : Realization ρ ν.toMeasure Q π G
      (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ) (hΔ : Δ ∈ Set.Ioo (0:ℝ) 1)
    (hq : 0 < Rigid.line Q 1) (hA : 0 < A) (h : Upper (3-Δ) A F)
    (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure)
    (hX : DensityReads (Sphere.calibrate hν hS hp hQ hd).2.1 (future.indicator F) X) :
    let z := Collision.adjust (Rigid.normalizer Q hq) (probeUnit ν S p)
    ∃ v : ℕ → Plane.Hilbert hν hv (ht.mono_left hu),
      Tendsto v atTop (𝓝 (j r hν hS ha hl hn hu hv ht he (fieldSource hx))) ∧
      ∀ m, Ultra.vector V (Quantum.state (fun i => Mesh.sample z (a i) (trimmed m F))) =
        Plane.realize hν hv (ht.mono_left hu) (v m) := by
  have hh := Sphere.calibrate hν hS hp hQ hd
  obtain ⟨v,hv',_,hY⟩ := compact_sources hν hS ha hl hn hh.2.2 hΔ h hA hX hx
  let J := j r hν hS ha hl hn hu hv ht he
  refine ⟨J ∘ v,(J.continuous.tendsto _).comp hv',fun m => ?_⟩
  obtain ⟨Y,hy,hY',hm⟩ := hY m
  rw [Function.comp_apply,← hm]
  unfold J
  rw [j_realize]
  exact Actual.vector r hν hS ha hl hn hu hv (Rigid.normalized_limit hν hS hp ha hl hq)
    hh.2.1 hh.2.2 hh.1 hA.le (trimmed_upper h m) (trimmed_compact _ _) hY' hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
