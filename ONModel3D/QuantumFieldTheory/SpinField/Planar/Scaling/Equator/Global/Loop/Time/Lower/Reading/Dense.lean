module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The actual angular record on a prescribed finite region is
exhausted by bounded tables of its finite digit prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Plane (Bit word block mem_block block_mono)
open Plane.Bridge (code code_embedding)
open Prior (flat)
open Recovery.Cell (information information_le measurable_local)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private def observe (A : Finset Sweep.Site) (k : ℕ) (σ : Ω) :
    UniqueCFT.Entropy.Pattern (block k A) :=
  readPattern (block k A) (word σ)

private abbrev record (A : Finset Sweep.Site) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (observe A k) inferInstance

private theorem record_le (A : Finset Sweep.Site) (k : ℕ) :
    record A k ≤ information (flat A : Set Site) := by
  have hm : Measurable (readPattern (block k A)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine (measurable_local (hm.comp Plane.measurable_word) ?_ :
    Measurable[information (flat A : Set Site)] (observe A k)).comap_le
  intro σ τ h
  funext b
  have hb : b.val.1 ∈ A := (mem_block.mp b.property).1
  change Plane.digit b.val.2 (σ (Plane.place b.val.1)) =
    Plane.digit b.val.2 (τ (Plane.place b.val.1))
  rw [h _ (mem_image_of_mem _ hb)]

private theorem record_mono (A : Finset Sweep.Site) : Monotone (record A) := by
  intro j k hjk
  let _ : MeasurableSpace Ω := record A k
  refine (Measurable.of_eval fun (b : ↥(block j A)) => ?_ : Measurable (observe A j)).comap_le
  exact (measurable_pi_apply (⟨b.val,block_mono hjk (Subset.refl A) b.property⟩ :
    ↥(block k A))).comp (comap_measurable (observe A k))

private theorem record_sup (A : Finset Sweep.Site) :
    (⨆ k, record A k) = information (flat A : Set Site) := by
  refine le_antisymm (iSup_le (record_le A)) ?_
  let _ : MeasurableSpace Ω := ⨆ k, record A k
  apply Measurable.comap_le
  refine Measurable.of_eval fun (x : (flat A : Set Site)) => ?_
  obtain ⟨i,hi,he⟩ := mem_image.mp x.property
  change Measurable[⨆ k, record A k] (fun σ : Ω => σ x.val)
  rw [← he]
  apply code_embedding.measurable_comp_iff.mp
  refine Measurable.of_eval fun k => ?_
  have hk : (i,k) ∈ block (k+1) A := mem_block.mpr ⟨hi,Nat.lt_succ_self k⟩
  exact ((measurable_pi_apply (⟨(i,k),hk⟩ : ↥(block (k+1) A))).comp
    (comap_measurable (observe A (k+1)))).mono (le_iSup (record A) (k+1)) le_rfl

private def clip (x : ℝ) := max 0 (min 1 x)

private theorem clip_range (x : ℝ) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_eq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : clip x = x := by
  rw [clip,min_eq_right hx.2,max_eq_right hx.1]

/-- Locality is preserved when approximating a bounded true-angle
test by a finite table on that region's digits. -/
theorem approximate (ν : ProbabilityMeasure Ω) (A : Finset Sweep.Site)
    {f : Ω → ℝ} (hf : Measurable f) (hA : DependsOn f (flat A : Set Site))
    (hb : ∀ σ, f σ ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (g : UniqueCFT.Entropy.Pattern (block k A) → ℝ),
      (∀ p, g p ∈ Set.Icc (0:ℝ) 1) ∧
      (∫ σ, |f σ - g (readPattern (block k A) (word σ))| ∂ν.toMeasure) < ε := by
  let μ := ν.toMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨record A,record_mono A,fun k => (record_le A k).trans (information_le _)⟩
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun σ => by rw [Real.norm_eq_abs,abs_of_nonneg (hb σ).1]; exact (hb σ).2)
  have hfm := (measurable_local hf hA).stronglyMeasurable
  have hsup : (⨆ k, ℱ k) = information (flat A : Set Site) := record_sup A
  have he : μ[f | ⨆ k, ℱ k] =ᵐ[μ] f := by
    rw [hsup]
    rw [condExp_of_stronglyMeasurable (information_le _) hfm hfi]
  let u (k : ℕ) := μ[f | ℱ k]
  have hl : ∀ᵐ σ ∂μ, Tendsto (fun k => u k σ) atTop (𝓝 (f σ)) := by
    filter_upwards [tendsto_ae_condExp (ℱ := ℱ) (μ := μ) f,he] with σ hσ hσ'
    simpa only [hσ'] using hσ
  have hcl : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hm (k : ℕ) : Measurable (u k) :=
    stronglyMeasurable_condExp.measurable.mono (ℱ.le k) le_rfl
  have hlim : Tendsto (fun k => ∫ σ, |f σ - clip (u k σ)| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun k σ => |f σ - clip (u k σ)|) (f := fun _ => 0) (fun _ => 1)
      (.of_forall fun k => (hf.sub (hcl.measurable.comp (hm k))).abs.aestronglyMeasurable)
      (.of_forall fun k => .of_forall fun σ => by
        have hh := clip_range (u k σ)
        rw [Real.norm_eq_abs,abs_abs,abs_le]
        exact ⟨by linarith only [(hb σ).1,hh.2],by linarith only [(hb σ).2,hh.1]⟩)
      (integrable_const _)
      (hl.mono fun σ hσ => by
        have hc := ((tendsto_const_nhds (x := f σ)).sub ((hcl.tendsto (f σ)).comp hσ)).abs
        simpa only [Function.comp_apply,clip_eq (hb σ),sub_self,abs_zero] using hc)
    simpa only [integral_zero] using h
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const hε).exists
  have hobs : Measurable[record A k] (u k) := stronglyMeasurable_condExp.measurable
  obtain ⟨g,_,hg⟩ := Measurable.exists_eq_measurable_comp (f := observe A k) hobs
  exact ⟨k,clip ∘ g,fun _ => clip_range _,by simpa only [hg,observe,Function.comp_apply] using hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading
end
