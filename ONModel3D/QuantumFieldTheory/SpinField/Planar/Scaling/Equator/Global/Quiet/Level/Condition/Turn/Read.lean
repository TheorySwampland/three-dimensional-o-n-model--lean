module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Ensemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! On every set containing the common spin, rotation by its inverse
preserves the reference measure and carries the graph marginal to
the field marginal. Their entropies therefore agree. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn

open MeasureTheory StatisticalMechanics Finset
open InformationTheory (klDiv klDiv_map_le)
open LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (Config Weight)
open Equator.Window.Ramp
open White (Sample base same)
open NonGaussian.Threshold (betaChi_pos)
open scoped ENNReal

variable {Λ S : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ} {w : Weight} {ν : Channel.State}

theorem white_eq (h : w.Fits ν S) (X : ℝ) :
    White.H ν X (truth S) = Equator.Prior.entropy ν S := by
  let F (p : Sample) := Real.log (w.dens S p.1)
  have hd : Dual.Density same base (White.law ν X) (truth S) F := by
    refine ⟨(w.continuous_log _).measurable.comp measurable_fst,?_,
      (White.spin_law X ν).integrable_comp_of_integrable
        (Equator.Prior.Volume.integrable (w.continuous_log _) _),?_⟩
    · intro x y hxy
      exact congrArg Real.log (w.dens_depends S fun i hi =>
        hxy (Sum.inl i) ((mem_truth _ _).mpr hi))
    intro g hg hu
    obtain ⟨u,hm,rfl⟩ := White.truth_factor hg hu
    have hr := (continuous_read (N := 2) S).measurable
    rw [White.spin_integral X ν (f := fun σ => u (read S σ)) (hm.comp hr),
      ← integral_map hr.aemeasurable hm.aestronglyMeasurable,h.marginal,
      integral_withDensity_eq_integral_toReal_smul (w.continuous_table _).measurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (w.table_pos _ _).le,smul_eq_mul,F,
      Real.exp_log (w.dens_pos _ _)]
    rw [← White.base_integral (f := fun η => w.table S η * u η) ((w.continuous_table _).measurable.mul hm)]
    exact integral_congr_ae (.of_forall fun p => (congrArg (· * u (read S p.1))
      (w.table_read S p.1)).trans (mul_comm _ _))
  have hz : ∑ i ∈ truth S, White.charge ν X i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    rfl
  rw [White.H,hz,zero_sub,hd.compute,h.entropy,neg_inj]
  exact (White.spin_integral X ν (w.continuous_log S).measurable).trans
    (h.integral (w.continuous_log S) (fun _ _ he => congrArg Real.log (w.dens_depends S he)))

private theorem whole (hi : Isolated o f) (hf : 0 ≤ f) :
    (pattern (ghost betaChi_pos.le o hf)).toMeasure.map (relativeSpin o) =
      (ensemble (tilted f)).toMeasure.map (read Λ) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have h := F.continuous.measurable
  rw [integral_map (continuous_relativeSpin o).measurable.aemeasurable h.aestronglyMeasurable,
    integral_map (continuous_read _).measurable.aemeasurable h.aestronglyMeasurable,
    ghost_mean hi hf,integral_tilted f h]

private theorem marginal (hi : Isolated o f) (hf : 0 ≤ f) (hs : S ⊆ Λ)
    (ho : o.val ∈ S) (σ : Config) :
    ((graphLaw (ghost betaChi_pos.le o hf) σ).toMeasure.map (read S)).map
      (relativeSpin (⟨o.val,ho⟩ : ↥S)) = (ensemble (tilted f)).toMeasure.map (read S) := by
  let x : ↥S := ⟨o.val,ho⟩
  let i := fun y : ↥S => (⟨y.val,hs y.property⟩ : ↥Λ)
  let r := fun η : Pattern 2 Λ => fun y => η (i y)
  have hr : Measurable r := Measurable.of_eval fun y => measurable_pi_apply (i y)
  have he : read (N := 2) S = r ∘ read Λ := rfl
  have hx : relativeSpin x ∘ r = r ∘ relativeSpin o := by
    funext η y
    change PhaseDiagram.XY.point.symm (if y = x then _ else _) =
      PhaseDiagram.XY.point.symm (if i y = o then _ else _)
    have hy : y = x ↔ i y = o := by simp only [Subtype.ext_iff,x,i]
    simp only [hy]
    rfl
  rw [he,← Measure.map_map hr (continuous_read _).measurable,Measure.map_map
    (continuous_relativeSpin x).measurable hr,hx,← Measure.map_map hr
    (continuous_relativeSpin o).measurable]
  have hg : (graphLaw (ghost betaChi_pos.le o hf) σ).toMeasure.map (read Λ) =
      (pattern (ghost betaChi_pos.le o hf)).toMeasure := (graph_pattern _ _).map_eq
  rw [hg,whole hi hf,Measure.map_map hr (continuous_read _).measurable]

theorem ghost_entropy (hi : Isolated o f) (hf : 0 ≤ f) (hs : S ⊆ Λ)
    (ho : o.val ∈ S) (σ : Config) (X : ℝ) :
    White.H (graphLaw (ghost betaChi_pos.le o hf) σ) X (truth S) =
      Equator.Prior.entropy (ensemble (tilted f)) S := by
  let x : ↥S := ⟨o.val,ho⟩
  have hx := (continuous_relativeSpin x).measurable
  have he : relativeSpin x ∘ relativeSpin x = id := funext (relativeSpin_twice x)
  have hr : (reference 2 S).map (relativeSpin x) = reference 2 S := (relativeSpin_preserving x).map_eq
  have hh (P : Measure (Pattern 2 S)) [IsFiniteMeasure P] :
      klDiv P (reference 2 S) = klDiv (P.map (relativeSpin x)) (reference 2 S) := by
    have h₁ := klDiv_map_le P (reference 2 S) hx
    have h₂ := klDiv_map_le (P.map (relativeSpin x)) (reference 2 S) hx
    rw [hr] at h₁
    rw [hr,Measure.map_map hx hx,he,Measure.map_id] at h₂
    exact le_antisymm h₂ h₁
  rw [white_eq (graph_fits _ _ hs),Equator.Prior.entropy,Equator.Prior.entropy,
    ← marginal hi hf hs ho σ,← hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn
end
