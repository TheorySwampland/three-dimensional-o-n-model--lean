module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Total

/-! The strong limits of clipped magnetic words give an isometric lift of the joint reconstruction into the physical plane space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Margin
open Critical.Vacuum (moment pairing reverseAdjoint adjointLetter)
open QFTInfra.WightmanAxiom
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (T : Traces hM.1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W)

local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

private theorem reverse_entry (w : List Letter) :
    reverseAdjoint (w.map Letter.entry) = w.reverse.map Letter.entry := by
  rw [reverseAdjoint,← List.map_reverse,List.map_map]
  apply congrArg (fun f : Letter → JointField.Letter 2 (Fin 2) => w.reverse.map f)
  funext b
  exact Prod.ext rfl (SchwartzMap.ext fun x => Complex.conj_ofReal (b.test x))

include hp hQ hq h₂ hy hd hr had hw hW

/-- The same isometry realizes the vacuum and every strong limit of the original clipped pulse words. -/
theorem strong_lift :
    ∃ I : E →ₗᵢ[ℂ] space Q, I A.vacuum.val = vacuum Q ∧
      ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
        (𝓝 (I (A.vector (w.map Letter.entry)))) := by
  choose X hX using fun w => cauchySeq_tendsto_of_complete
    (T.product_cauchy r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd w)
  let a (w : List Letter) := A.vector (w.map Letter.entry)
  have hGram : SameGram a X := by
    intro u v
    have h := (T.product_pair_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd u v).comp
      tendsto_atTop_diagonal
    have he : moment W ((u.reverse ++ v).map Letter.entry) = ⟪a u,a v⟫_ℂ := by
      change _ = ⟪A.vector (u.map Letter.entry),A.vector (v.map Letter.entry)⟫_ℂ
      rw [← Projection.Reeh.pairing_vector hr had hw,pairing,reverse_entry,List.map_append]
    rw [he] at h
    exact tendsto_nhds_unique ((hX u).inner (𝕜 := ℂ) (hX v)) h
  let hdense := Transfer.letter_total hr had hw hW
  let I := hGram.isometry hdense
  refine ⟨I,?_,?_⟩
  · have h₀ : Tendsto (fun n => T.product H n [] (vacuum Q)) atTop (𝓝 (vacuum Q)) := by
      simpa only [T.product_nil,one_apply_eq_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => vacuum Q) atTop (𝓝 (vacuum Q)))
    change I (a []) = _
    rw [hGram.isometry_apply hdense]
    exact tendsto_nhds_unique (hX []) h₀
  · intro w
    change Tendsto _ _ (𝓝 (I (a w)))
    rw [hGram.isometry_apply hdense]
    exact hX w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
end
