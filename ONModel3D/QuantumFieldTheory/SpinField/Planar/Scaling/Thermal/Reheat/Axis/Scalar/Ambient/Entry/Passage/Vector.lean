module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabMeshSquare

/-! Convergence in measure of finitely many channels persists under a moving continuous reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage

open Critical Filter MeasureTheory
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law.Limit
open scoped OnePoint Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsFiniteMeasure ρ]
    {D : Type} [Fintype D]
    {X : ℕ → Ξ → D → ℝ} {Y : Ξ → D → ℝ}

omit [IsFiniteMeasure ρ] [Fintype D] in
private theorem extract
    (h : ∀ i, TendstoInMeasure ρ (fun n ξ => X n ξ i) atTop (fun ξ => Y ξ i))
    (s : Finset D) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ ξ ∂ρ, ∀ i ∈ s,
      Tendsto (fun n => X (u n) ξ i) atTop (𝓝 (Y ξ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,ae_of_all _ fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨v,hv,hv'⟩ := ((h i).comp hu.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨u ∘ v,hu.comp hv,?_⟩
    filter_upwards [hu',hv'] with ξ hξ hξ' j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hξ'
    exact (hξ j hj).comp hv.tendsto_atTop

theorem vector_limit {F : Stage → (D → ℝ) → ℝ} (hf : Continuous F.uncurry)
    (hX : ∀ n, Measurable (X n))
    (h : ∀ i, TendstoInMeasure ρ (fun n ξ => X n ξ i) atTop (fun ξ => Y ξ i)) :
    TendstoInMeasure ρ (fun (n : ℕ) ξ => F n (X n ξ)) atTop (fun ξ => F ∞ (Y ξ)) := by
  have hm (n : ℕ) : Continuous (F n) := hf.comp (continuous_const.prodMk continuous_id)
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((hm n).measurable.comp (hX n)).aestronglyMeasurable)).mpr ?_
  intro s hs
  obtain ⟨u,hu,hh⟩ := extract (X := X ∘ s) (Y := Y) (fun i => (h i).comp hs.tendsto_atTop)
    Finset.univ
  have hstage : Tendsto (fun n : ℕ => (n : Stage)) atTop (𝓝 ∞) :=
    (OnePoint.continuous_iff_from_nat (id : Stage → Stage)).mp continuous_id
  refine ⟨u,hu,?_⟩
  filter_upwards [hh] with ξ hξ
  have he : Tendsto (fun n => X (s (u n)) ξ) atTop (𝓝 (Y ξ)) :=
    tendsto_pi_nhds.mpr fun i => hξ i (Finset.mem_univ i)
  exact (hf.tendsto _).comp ((hstage.comp (hs.comp hu).tendsto_atTop).prodMk_nhds he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage
end
