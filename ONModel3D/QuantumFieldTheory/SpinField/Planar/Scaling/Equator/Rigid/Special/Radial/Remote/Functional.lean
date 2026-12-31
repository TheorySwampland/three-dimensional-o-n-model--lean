module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Limit

/-! Keep one linear reading for the grouped input, including
tables between the two boxes. Only bounded samples are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Mobius Mobius.Table
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

def Samples (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R)
    (X : ℕ → Observable) (U : Ultrafilter ℕ) (Λ : Table →ₗ[ℝ] ℝ) : Prop :=
  ∀ T a, Tendsto (sampled hν m X T) U (𝓝 a) → Λ T = a

theorem Samples.bounded (h : Samples hν m X U Λ) {T : Table} {B : ℝ}
    (hb : ∀ᶠ i in U, |sampled hν m X T i| ≤ B) :
    Tendsto (sampled hν m X T) U (𝓝 (Λ T)) ∧ |Λ T| ≤ B := by
  have hmem : Set.Icc (-B) B ∈ U.map (sampled hν m X T) := hb.mono fun _ hi => abs_le.mp hi
  obtain ⟨a,ha,ht⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_Icc (a := -B) (b := B)) _ hmem
  rw [h T a ht]
  exact ⟨ht,abs_le.mpr ha⟩

theorem samples (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R)
    (hb : ∀ᶠ i in U, IsBoundedObservable (X i)) :
    ∃ Λ, Samples hν m X U Λ := by
  let L := sampled hν m X
  have hadd (T S : Table) : ∀ᶠ i in U, L (T+S) i = L T i + L S i := by
    filter_upwards [hb] with i hi
    have hint (T : Table) : Integrable (fun σ => X i σ * m.read hν T i σ) ν.toMeasure :=
      (hi.mul (sample_bounded _ _ _)).integrable _
    unfold L sampled
    rw [← integral_add (hint T) (hint S)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Mesh.read,sample_add,Pi.add_apply,mul_add]
  have hmul (c : ℝ) (T : Table) (i : ℕ) : L (c • T) i = c * L T i := by
    unfold L sampled
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Mesh.read,sample_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  let E : Submodule ℝ Table :=
    { carrier := {T | ∃ a, Tendsto (L T) U (𝓝 a)}
      zero_mem' := by
        refine ⟨0,tendsto_const_nhds.congr fun i => ?_⟩
        simpa only [zero_smul,zero_mul] using (hmul 0 0 i).symm
      add_mem' := by
        rintro Y Z ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨_,(ha.add hb).congr' ((hadd Y Z).mono fun _ h => h.symm)⟩
      smul_mem' := by
        rintro c Y ⟨a,ha⟩
        exact ⟨_,(ha.const_mul c).congr fun i => (hmul c Y i).symm⟩ }
  choose f hf using (show ∀ Y : E, ∃ a, Tendsto (L Y.val) U (𝓝 a) from fun Y => Y.property)
  let G : E →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun Y Z => tendsto_nhds_unique (hf (Y+Z))
        (((hf Y).add (hf Z)).congr' ((hadd Y Z).mono fun _ h => h.symm))
      map_smul' := fun c Y => tendsto_nhds_unique (hf (c • Y))
        (((hf Y).const_mul c).congr fun i => (hmul c Y i).symm) }
  obtain ⟨Λ,hΛ⟩ := G.exists_extend
  refine ⟨Λ,fun T a ha => ?_⟩
  let Y : E := ⟨T,a,ha⟩
  exact (show Λ T = f Y from LinearMap.congr_fun hΛ Y).trans (tendsto_nhds_unique (hf Y) ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote
end
