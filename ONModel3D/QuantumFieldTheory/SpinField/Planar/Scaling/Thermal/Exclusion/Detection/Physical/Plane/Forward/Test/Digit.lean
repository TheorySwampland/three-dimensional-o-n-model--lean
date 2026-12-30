module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Choose
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Probability.Martingale.Convergence

/-! Approximate a bounded reading using a finite selector on the
remote sites. The full patch remains available at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

open StatisticalMechanics CenterPlane MeasurableSpace

abbrev Bits (n : ℕ) := Fin n × Fin n → Bool

namespace Bits

variable {L Y : Set Site} {τ : Patch.Spin} {X : Reading}

def code (τ : Patch.Spin) (Y : Set Site) (n : ℕ) (σ : Patch.Spin) : Bits n :=
  fun p => (natGeneratingSequence Patch.Spin p.2).piecewise (fun _ => true) (fun _ => false)
    (keep (Y ∩ (box p.1 : Set Site)) τ σ)

theorem measurable (τ : Patch.Spin) (Y : Set Site) (n : ℕ) :
    Measurable (code τ Y n) :=
  Measurable.of_eval fun p =>
    (measurable_const.piecewise (measurableSet_natGeneratingSequence p.2)
      measurable_const).comp (keep _ τ).continuous.measurable

theorem support (τ : Patch.Spin) (Y : Set Site) (n : ℕ) :
    ∃ D : Finset Site, (D : Set Site) ⊆ Y ∧ DependsOn (code τ Y n) (D : Set Site) := by
  let E := (Finset.range n).biUnion box
  refine ⟨E.filter (· ∈ Y),fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  intro σ ρ h
  funext p
  have he : keep (Y ∩ (box p.1 : Set Site)) τ σ = keep (Y ∩ (box p.1 : Set Site)) τ ρ := by
    refine dependsOn_keep _ _ fun x hx => h x (Finset.mem_filter.mpr ⟨?_,hx.1⟩)
    exact Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_range.mpr p.1.isLt,hx.2⟩
  exact congrArg ((natGeneratingSequence Patch.Spin p.2).piecewise
    (fun _ => true) (fun _ => false)) he

def joint (τ : Patch.Spin) (L Y : Set Site) (n : ℕ) (σ : Patch.Spin) :=
  (keep L τ σ,code τ Y n σ)

@[instance_reducible] def panel (τ : Patch.Spin) (L Y : Set Site) (n : ℕ) :=
  MeasurableSpace.comap (joint τ L Y n) inferInstance

theorem panel_mono (τ : Patch.Spin) (L Y : Set Site) : Monotone (panel τ L Y) := by
  intro m n h
  let r : Bits n → Bits m := fun u p => u (Fin.castLE h p.1,Fin.castLE h p.2)
  have hr := measurable_of_countable r
  have hu : Measurable[panel τ L Y n] (joint τ L Y n) := comap_measurable _
  exact (hu.fst.prodMk (hr.comp hu.snd)).comap_le

def chain (τ : Patch.Spin) (L Y : Set Site) :
    Filtration ℕ (inferInstance : MeasurableSpace Patch.Spin) :=
  ⟨panel τ L Y,panel_mono τ L Y,fun n =>
    ((keep L τ).continuous.measurable.prodMk (measurable τ Y n)).comap_le⟩

theorem window (τ : Patch.Spin) (L Y : Set Site) (k : ℕ) :
    Measurable[⨆ n, panel τ L Y n] (keep (Y ∩ (box k : Set Site)) τ) := by
  apply Measurable.of_le_map
  refine (generateFrom_natGeneratingSequence Patch.Spin).ge.trans (generateFrom_le ?_)
  rintro _ ⟨j,rfl⟩
  let n := k+j+1
  let p : Fin n × Fin n := (⟨k,by unfold n; omega⟩,⟨j,by unfold n; omega⟩)
  refine (le_iSup (panel τ L Y) n) _ ?_
  refine ⟨(fun q : Patch.Spin × Bits n => q.2 p) ⁻¹' {true},
    ((measurable_pi_apply p).comp measurable_snd) (measurableSet_singleton true),?_⟩
  ext σ
  change code τ Y n σ p = true ↔ keep (Y ∩ (box k : Set Site)) τ σ ∈
    natGeneratingSequence Patch.Spin j
  by_cases h : keep (Y ∩ (box k : Set Site)) τ σ ∈ natGeneratingSequence Patch.Spin j <;>
    simp [code,p,h]

theorem full (τ : Patch.Spin) (hx : Valid X) (hd : DependsOn X (L ∪ Y)) :
    Measurable[⨆ n, panel τ L Y n] X := by
  have hl : Measurable[⨆ n, panel τ L Y n] (keep L τ) :=
    (comap_measurable (joint τ L Y 0)).fst.mono (le_iSup (panel τ L Y) 0) le_rfl
  have hy : observed 2 Y ≤ ⨆ n, panel τ L Y n := by
    rw [← iSup_observed]
    refine iSup_le fun n E hE => ?_
    have he : keep (Y ∩ (box n : Set Site)) τ ⁻¹' E = E :=
      Set.ext fun σ => hE.2 _ _ fun _ hn => keep_mem _ _ hn
    rw [← he]
    exact window τ L Y n hE.1
  have hv := (measurable_observed (keep Y τ).continuous.measurable
    (dependsOn_keep Y τ)).mono hy le_rfl
  have he : X = X ∘ paste L ∘ (fun σ => (keep L τ σ,keep Y τ σ)) := by
    funext σ
    refine hd fun x h => ?_
    by_cases ha : x ∈ L
    · simp [paste,keep_mem _ _ ha]
    simp [paste,keep,ha,h.resolve_left ha]
  rw [he]
  exact hx.1.comp ((paste_measurable L).comp (hl.prodMk hv))

theorem approximate (τ : Patch.Spin) (μ : Measure Patch.Spin) [IsFiniteMeasure μ]
    (hx : Valid X) (hd : DependsOn X (L ∪ Y)) :
    ∃ F : (n : ℕ) → Bits n → Reading, (∀ n i, Valid (F n i)) ∧
      (∀ n i, DependsOn (F n i) L) ∧
      ∀ᵐ σ ∂μ, Tendsto (fun n => Forward.select (code τ Y n) (F n) σ) atTop (𝓝 (X σ)) := by
  let ℱ := chain τ L Y
  have hlim := (hx.int μ).tendsto_ae_condExp (ℱ := ℱ) (full τ hx hd).stronglyMeasurable
  have hm (n) : Measurable[panel τ L Y n] (μ[X | ℱ n]) := stronglyMeasurable_condExp.measurable
  choose W hw he using fun n => (hm n).exists_eq_measurable_comp (f := joint τ L Y n)
  let F (n) (i : Bits n) (σ : Patch.Spin) := min 1 (max 0 (W n (keep L τ σ,i)))
  refine ⟨F,fun n i => ?_,fun n i σ ρ h => ?_,?_⟩
  · exact ⟨measurable_const.min (measurable_const.max
      ((hw n).comp ((keep L τ).continuous.measurable.prodMk measurable_const))),
      fun _ => ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩⟩
  · simp only [F,dependsOn_keep L τ h]
  filter_upwards [hlim] with σ hσ
  have ht := (tendsto_const_nhds (x := (1:ℝ))).min ((tendsto_const_nhds (x := (0:ℝ))).max hσ)
  rw [max_eq_right (hx.2 σ).1,min_eq_right (hx.2 σ).2] at ht
  exact ht.congr fun n => by rw [he n]; rfl

end Bits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
