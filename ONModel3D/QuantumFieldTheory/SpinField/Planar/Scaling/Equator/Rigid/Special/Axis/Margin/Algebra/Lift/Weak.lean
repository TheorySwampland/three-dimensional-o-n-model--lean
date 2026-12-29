module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Local

/-! A clipped local letter commutes weakly with the physical commutant after all the word vectors converge strongly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Equator.Loop.Time
open Light.Plane (Hilbert localNet time)
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (j)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology InnerProductSpace

private theorem clipped_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Traces hm) {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))
    (J : space Q →ₗᵢ[ℂ] E) (b : Letter) (n : ℕ) {B D : E →L[ℂ] E}
    (hself : IsSelfAdjoint D) (hcomm : D * B = B * D)
    (hact : ∀ x, D (J x) = J (T.pulse H b (level_pos n) x)) (u v : List Letter) :
    ⟪B (J (T.product H n u (vacuum Q))),J (T.product H n (b :: v) (vacuum Q))⟫_ℂ =
      ⟪B (J (T.product H n (b :: u) (vacuum Q))),J (T.product H n v (vacuum Q))⟫_ℂ := by
  let Y (w : List Letter) := J (T.product H n w (vacuum Q))
  have hcons (w : List Letter) : Y (b :: w) = D (Y w) := by
    dsimp only [Y]
    rw [hact,T.product_cons,mul_apply_eq_comp]
  change ⟪B (Y u),Y (b :: v)⟫_ℂ = ⟪B (Y (b :: u)),Y v⟫_ℂ
  rw [hcons v,hcons u,← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself).apply_clm,
    ← mul_apply_eq_comp,hcomm]
  rfl

private theorem inner_limit_eq {E F κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : E →ₗᵢ[ℂ] F) (B : F →L[ℂ] F)
    {Y : κ → ℕ → E} {Z : κ → E} (hY : ∀ w, Tendsto (Y w) atTop (𝓝 (Z w)))
    (u v u' v' : κ)
    (he : ∀ n, ⟪B (J (Y u n)),J (Y v n)⟫_ℂ = ⟪B (J (Y u' n)),J (Y v' n)⟫_ℂ) :
    ⟪B (J (Z u)),J (Z v)⟫_ℂ = ⟪B (J (Z u')),J (Z v')⟫_ℂ := by
  have hj (w : κ) : Tendsto (fun n => J (Y w n)) atTop (𝓝 (J (Z w))) :=
    (J.isometry.isEmbedding.tendsto_nhds_iff).mp (hY w)
  have hb (w : κ) : Tendsto (fun n => B (J (Y w n))) atTop (𝓝 (B (J (Z w)))) :=
    (B.continuous.tendsto _).comp (hj w)
  exact tendsto_nhds_unique_of_eventuallyEq ((hb u).inner (𝕜 := ℂ) (hj v))
    ((hb u').inner (𝕜 := ℂ) (hj v')) (.of_forall he)

private theorem clipped_weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Traces hm) {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))
    (J : space Q →ₗᵢ[ℂ] E) (B : E →L[ℂ] E) (b : Letter) (u v : List Letter)
    (Z : List Letter → space Q)
    (hlim : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop (𝓝 (Z w)))
    (hlocal : ∀ n : ℕ, ∃ D : E →L[ℂ] E, IsSelfAdjoint D ∧ D * B = B * D ∧
      ∀ x, D (J x) = J (T.pulse H b (level_pos n) x)) :
    ⟪B (J (Z u)),J (Z (b :: v))⟫_ℂ = ⟪B (J (Z (b :: u))),J (Z v)⟫_ℂ := by
  apply inner_limit_eq J B hlim u (b :: v) (b :: u) v
  intro n
  obtain ⟨D,hself,hcomm,hact⟩ := hlocal n
  exact clipped_weak T H J b n hself hcomm hact u v

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}

/-- Commutation with a local letter persists in the strong isometric lift of words. -/
theorem lifted_weak
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {hm : RepresentsMoments Q M} (T : Traces hm)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))

    {G : Ground (Hilbert hν hv (ht.mono_left hu))}
    {T₀ : Translation (Hilbert hν hv (ht.mono_left hu))}
    (hT : T₀.Covariant G.net.alg)
    (htime : ∀ s : ℝ, T₀.op (ofSpaceTime s 0 0) = time hν hv (ht.mono_left hu) s)
    (hball : ∀ y : ℂ, ∀ r > 0, localNet hν hv (ht.mono_left hu) (Metric.ball y r) ≤
      planeNet G.net (Metric.ball y r))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} (I : E →ₗᵢ[ℂ] space Q)

    (hI : ∀ w : List Letter, Tendsto
      (fun n => T.product (physical_clock r hν hS ha hl hn hu hv ht he) n w (vacuum Q))
      atTop (𝓝 (I (A.vector (w.map Letter.entry)))))
    {O : Set UniqueCFT.Geometry.Wedge.Point} {B : Hilbert hν hv (ht.mono_left hu) →L[ℂ] Hilbert hν hv (ht.mono_left hu)}
    (hB : B ∈ (G.net.alg O).commutant) (u v : List Letter) (b : Letter) (hb : b.LocalIn O) :
    ⟪B (j r hν hS ha hl hn hu hv ht he (I (A.vector (u.map Letter.entry)))),
      j r hν hS ha hl hn hu hv ht he (I (A.vector (b.entry :: v.map Letter.entry)))⟫_ℂ =
    ⟪B (j r hν hS ha hl hn hu hv ht he (I (A.vector (b.entry :: u.map Letter.entry)))),
      j r hν hS ha hl hn hu hv ht he (I (A.vector (v.map Letter.entry)))⟫_ℂ := by
  refine clipped_weak_limit T (physical_clock r hν hS ha hl hn hu hv ht he)
    (j r hν hS ha hl hn hu hv ht he) B b u v (fun w => I (A.vector (w.map Letter.entry))) hI ?_
  intro n
  obtain ⟨D,hD,hself,hact⟩ := T.local_pulse_in r hν hS ha hl hn hu hv ht he hp hQ
    hq h₂ hy hd (G := G) (T₀ := T₀) hT htime hball (O := O) hb (level_pos n)
  exact ⟨D,hself,VonNeumannAlgebra.mem_commutant_iff.mp hB D hD,hact⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
end
