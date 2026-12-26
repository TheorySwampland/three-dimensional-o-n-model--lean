module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Calibration
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Extract
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Determine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-! A single family of magnetic laws defined on all free tails.
On a tail containing the record set, first replace the other indices
by records farther out. The replacement preserves the ultralimit
and ensures strict negativity for every extracted subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical Critical.Interaction NonGaussian Scaling Filter QFTInfra.WightmanAxiom
open Scaling.Collision (UnitFn)
open Scaling.FirstZero (RegularLaw law_regular)
open Scaling.FirstZero.Orbit (lawAt Snapshot)
open Scaling.FirstZero.Return (Tail determine)
open Harmonic.Magnetic (mesh)

variable {ν : History.State} {z : UnitFn} {E : Set ℕ} {η : ℝ} {S : LatticeFamily}

private theorem reindex (U : Tail) (E : Set ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ f =ᶠ[U.val] id ∧ (E ∈ U.val → ∀ i, f i ∈ E) := by
  classical
  by_cases he : E ∈ U.val
  · have hm : ∀ᶠ i in (U.val : Filter ℕ), i ∈ E := he
    choose b hb hb' using fun n => (((eventually_ge_atTop n).filter_mono U.property).and hm).exists
    let f := fun i => if i ∈ E then i else b i
    have h (n) : n ≤ f n := by
      unfold f
      split
      · exact le_rfl
      exact hb n
    refine ⟨f,tendsto_atTop_mono h tendsto_id,hm.mono fun i hi => ite_eq_left hi,fun _ i => ?_⟩
    unfold f
    split
    · assumption
    exact hb' i
  exact ⟨id,tendsto_id,EventuallyEq.rfl,fun h => (he h).elim⟩

private theorem single (hz : Calibrated ν z E) (hr : Length.Rich ν η E) (hS : IsRawField S)
    (U : Tail) : ∃ μ, Snapshot ν S z μ U ∧ (E ∈ U.val → Strict μ) := by
  let K := {μ : FieldLaw 2 | (∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
    Reconstructs μ M W) ∧ (E ∈ U.val → Strict μ)}
  let X := lawAt ν S z
  have hx (n : ℕ) : RegularLaw (X n) := law_regular hz.free hS z (mesh n)
  obtain ⟨f,hf,hfe,hE⟩ := reindex U E
  have hl : ∃ μ ∈ K, HasFieldLimit (U.val : Filter ℕ) (X ∘ f) μ := by
    refine determine (fun n => (hx (f n)).products) (fun a ha => ?_) U
    obtain ⟨k,μ,hk,hlim,hrec,hst⟩ := extract hz hr hS (hf.comp ha)
    exact ⟨k,μ,hk,⟨hrec,fun he => hst (Eventually.of_forall fun n => hE he _)⟩,hlim⟩
  obtain ⟨μ,⟨hrec,hst⟩,hlim⟩ := hl
  have hw : HasFieldLimit (U.val : Filter ℕ) X μ := by
    refine ⟨hlim.1.congr' (hfe.fun_comp X),fun n g => ⟨(hlim.2 n g).1,
      fun j => (hx j).products n g,?_⟩⟩
    exact (hlim.2 n g).2.2.congr' (hfe.fun_comp (fun j => mixedMoment (X j) g))
  exact ⟨μ,⟨hz.separated,hS,hw,hrec,RegularLaw.of_limit hx hw⟩,hst⟩

theorem family (hz : Calibrated ν z E) (hr : Length.Rich ν η E) (hS : IsRawField S) :
    ∃ F : Tail → FieldLaw 2, (∀ U, Snapshot ν S z (F U) U) ∧
      ∀ U, E ∈ U.val → Strict (F U) := by
  choose F hF hs using single hz hr hS
  exact ⟨F,hF,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
