module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Edge

/-! Continue a sector reading against all projected ordered words. Each
word only needs its own short strip. Reflection transports its angular
increment to the sector reading on the entire long interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (lorentzBoost)
open Recovery.Plane (space futureSpace vacuum project Realization)
open Recovery.Plane.Embedding (pull)
open Recovery.Strong.Magnetic (info)
open Equator.Loop.Time
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (Total)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem total_equiv {B ι : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (e : E ≃ₗᵢ[ℂ] B) {v : ι → B} (hv : Total v) : Total (fun i => e.symm (v i)) := by
  let L := Submodule.span ℂ (range fun i => e.symm (v i))
  let D := L.topologicalClosure
  intro x
  change x ∈ D
  rw [← e.symm_apply_apply x]
  refine hv.induction (P := fun y => e.symm y ∈ D)
    (L.isClosed_topologicalClosure.preimage e.symm.continuous)
    (fun i => L.le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩)) ?_ ?_ ?_ (e x)
  · rw [map_zero]
    exact D.zero_mem
  · intro x y hx hy
    rw [map_add]
    exact D.add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact D.smul_mem c hx

variable [CompleteSpace E] {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

theorem sample_reach {ι : Type*} (X : ι → Lp ℂ 2 Q.toMeasure)
    (e : E ≃ₗᵢ[ℂ] space Q) (B : ℝ → E ≃ₗᵢ[ℂ] E)
    (hu : ∀ t y, B (-t) (B t y) = y)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hx : Total (fun i => project Q (X i)))
    (hc : ∀ i, ∃ α > 0, ∃ F : ℂ → E,
      DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < α} ∧ ContinuousOn F (strip α) ∧
      e (F 0) = project Q (X i) ∧
      (∀ θ ∈ Icc 0 α, pull (ht θ) (X i) ∈ futureSpace Q ∧
        e (F (θ * Complex.I)) = project Q (pull (ht θ) (X i))) ∧
      (∀ t : ℝ, ∀ z ∈ strip α, F (t+z) = B t (F z)))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (Y : Lp ℂ 2 Q.toMeasure)
    (hY : AEStronglyMeasurable[info (tiltSector θ)] (⇑Y) Q.toMeasure) :
    Reach (fun t => B t) (e.symm (project Q Y)) (e.symm (project Q (pull (ht θ) Y))) θ := by
  let g (s : ℝ) := e.symm (project Q (pull (ht s) Y))
  have hg : Continuous g := e.symm.continuous.comp ((project Q).continuous.comp (tilt_pull ht Y))
  have he : g 0 = e.symm (project Q Y) := by dsimp only [g]; rw [pull_tilt_zero]
  rw [← he]
  refine reach_of_total (total_equiv e hx) hu hg fun i => ?_
  obtain ⟨α,hα,F,hd,hF,h₀,hp,hr⟩ := hc i
  refine ⟨α,F,hα,hd,hF,?_,?_⟩
  · intro t
    have h : (0 : ℂ) ∈ strip α := by simpa [strip] using hα.le
    rw [← h₀,e.symm_apply_apply,← hr t 0 h,add_zero]
  · intro r s v hr hs hr' hv hv'
    obtain ⟨h₁,h₁'⟩ := hp v ⟨hv,(le_add_of_nonneg_right hs).trans hv'⟩
    obtain ⟨h₂,h₂'⟩ := hp (v+s) ⟨add_nonneg hv hs,hv'⟩
    have h₃ := tilt_pull_future hθ ⟨add_nonneg hr hs,hr'⟩ (ht (r+s)) hY
    have h₄ := tilt_pull_future hθ ⟨hr,(le_add_of_nonneg_right hs).trans hr'⟩ (ht r) hY
    rw [← e.inner_map_map (g (r+s)),← e.inner_map_map (g r),h₁',h₂']
    simp only [g,e.apply_symm_apply]
    exact tilt_project_inner ht hν hS ha hl hn h₃ h₁ h₄ h₂

theorem lorentz_reach
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {p : RealTest}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    {A : JointField 2 E (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (T : Traces hM.1) (e : E ≃ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto
      (fun n => T.product (physical_clock r hν hS ha hl hn hu hv ht he) n w (vacuum Q)) atTop
      (𝓝 (e (A.vector (w.map Letter.entry)))))
    (hrot : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (Y : Lp ℂ 2 Q.toMeasure)
    (hY : AEStronglyMeasurable[info (tiltSector θ)] (⇑Y) Q.toMeasure) :
    Reach (fun t => lorentzBoost hr had hw hM.2.2.2.1 t)
      (e.symm (project Q Y)) (e.symm (project Q (pull (hrot θ) Y))) θ := by
  let X := fun v : Σ m, (Fin m → Fin 2) × OrderedTest m =>
    sampleWord (FirstZero.cluster_regular hν hS hp hQ) v.2.1 v.2.2
  let B := lorentzBoost hr had hw hM.2.2.2.1
  refine sample_reach hν hS ha hl hn X e B ?_ hrot (sample_total hν hS ha hl hn hp hQ T) ?_ hθ Y hY
  · intro t y
    have h := Margin.Wedge.lorentzBoost_add hr had hw hM.2.2.2.1 (-t) t
    rw [neg_add_cancel] at h
    exact congrArg (fun R : E ≃ₗᵢ[ℂ] E => R y)
      (h.symm.trans (Margin.Wedge.lorentzBoost_zero hr had hw hM.2.2.2.1))
  · intro i
    exact word_continuation r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T
      e.toLinearIsometry hI hrot i.2.1 i.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
