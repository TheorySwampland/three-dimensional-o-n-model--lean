module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Total

/-! The strong limits of clipped magnetic words give an isometric lift of the joint reconstruction into the physical plane space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Margin
open Critical.Vacuum (moment pairing reverseAdjoint adjointLetter)
open QFTInfra.WightmanAxiom
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)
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

private theorem reverse_entry (w : List Slice) :
    reverseAdjoint (w.map Slice.entry) = w.reverse.map Slice.entry := by
  rw [reverseAdjoint,← List.map_reverse,List.map_map]
  apply congrArg (fun f : Slice → JointField.Letter 2 (Fin 2) => w.reverse.map f)
  funext b
  exact Prod.ext rfl (SchwartzMap.ext fun x => Complex.conj_ofReal (b.test x))

include hp hQ hq h₂ hy hd hr had hw hW

/-- Independent time windows have strong limits under the same isometry as the original letters. -/
theorem strong_window_limit (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto
      (fun n => T.product (physical_clock r hν hS ha hl hn hu hv ht he) n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry))))) (w : List Slice) :
    Tendsto (fun n => T.productWindow H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Slice.entry)))) := by
  choose X hX using fun u => cauchySeq_tendsto_of_complete
    (T.productWindow_cauchy r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd u)
  let a (u : List Slice) := A.vector (u.map Slice.entry)
  have hGram : SameGram a X := by
    intro u v
    have h := (T.productWindow_pair_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd u v).comp
      tendsto_atTop_diagonal
    have he : moment W ((u.reverse ++ v).map Slice.entry) = ⟪a u,a v⟫_ℂ := by
      change _ = ⟪A.vector (u.map Slice.entry),A.vector (v.map Slice.entry)⟫_ℂ
      rw [← Projection.Reeh.pairing_vector hr had hw,pairing,reverse_entry,List.map_append]
    rw [he] at h
    exact tendsto_nhds_unique ((hX u).inner (𝕜 := ℂ) (hX v)) h
  have hentry (u : List Letter) : (u.map Letter.asWindow).map Slice.entry = u.map Letter.entry := by
    simp only [List.map_map, Function.comp_def, Letter.asWindow_entry]
  let htotal := Transfer.letter_total hr had hw hW
  have hdense : Total a := by
    apply Dense.mono _ htotal
    apply Submodule.span_mono
    rintro _ ⟨u,rfl⟩
    exact ⟨u.map Letter.asWindow, congrArg A.vector (hentry u)⟩
  let J := hGram.isometry hdense
  have hJ : J.toContinuousLinearMap = I.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on htotal
    rintro _ ⟨u,rfl⟩
    change J (A.vector (u.map Letter.entry)) = I (A.vector (u.map Letter.entry))
    have hu : Tendsto (fun n => T.product H n u (vacuum Q)) atTop
        (𝓝 (X (u.map Letter.asWindow))) :=
      (hX (u.map Letter.asWindow)).congr fun n =>
        DFunLike.congr_fun (T.productWindow_asWindow H n u) (vacuum Q)
    have he : a (u.map Letter.asWindow) = A.vector (u.map Letter.entry) := congrArg A.vector (hentry u)
    calc
      _ = J (a (u.map Letter.asWindow)) := congrArg J he.symm
      _ = X (u.map Letter.asWindow) := hGram.isometry_apply hdense _
      _ = _ := tendsto_nhds_unique hu (hI u)
  have hw' : I (a w) = X w := by
    rw [← show J (a w) = I (a w) from DFunLike.congr_fun hJ (a w)]
    exact hGram.isometry_apply hdense w
  change Tendsto _ _ (𝓝 (I (a w)))
  rw [hw']
  exact hX w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
end
