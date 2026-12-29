module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Reading

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

theorem mirror_hit (y : Row s) (σ : Config) : reflection 0 0 σ ∈ hit y ↔ σ ∈ hit y :=
  agree (fun i hi => congrArg σ (Stiffness.Markov.mirror_level
    (show i ∈ level 0 0 from area_plane s hi))) y

theorem reflect_twice (σ : Config) : reflection 0 0 (reflection 0 0 σ) = σ := by
  funext i
  change σ (mirror 0 0 (mirror 0 0 i)) = σ i
  exact congrArg σ (by simpa only [Stiffness.Markov.mirror_symm] using (mirror 0 0).symm_apply_apply i)

theorem mask_bound {A : Set Config} {V : Config → ℂ} (hb : Bounded V) :
    Bounded (A.indicator V) := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨C,fun σ => (norm_indicator_le_norm_self _ _).trans (hC σ)⟩

def mask (y : Row s) (V : Reading) : Reading :=
  ⟨(hit y).indicator V.val,
    (measurable_read V).indicator (observed_mono (Stiffness.Markov.level_subset_upper 0 0)
      _ (observed_hit y)),mask_bound (bound_read V)⟩

theorem norm_mask (ν : ProbabilityMeasure Config) (y : Row s) (V : Reading) :
    ‖compress ν (mask y V)‖ ≤ ‖compress ν V‖ := by
  have hm : ⇑(compress ν (mask y V)).val =ᵐ[ν.toMeasure]
      (hit y).indicator (mean ν 0 0 V.val) :=
    (compress_ae ν (mask y V)).trans
      (condExp_indicator ((read_memLp ν V).integrable one_le_two) (observed_hit y))
  change ‖(compress ν (mask y V)).val‖ ≤ ‖(compress ν V).val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hm,compress_ae ν V] with σ he hv
  rw [he,hv]
  exact norm_indicator_le_norm_self _ _

variable {x y : Row s} (B : Gate x y)

def value (σ : Config) : ℂ :=
  (hit x).indicator (fun ω => (B.factor (reflection 0 0 ω) : ℂ)) σ

theorem value_measurable : Measurable[observed 2 (upper 0 0)] (value B) := by
  have h : Measurable[observed 2 (lower 0 0)] (fun σ => (B.factor σ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_observed B.continuous_factor.measurable (sideFactor_depends s B.rot))
  exact (reflection_read (j := 0) (m := 0) (b := true) h).indicator
    (observed_mono (Stiffness.Markov.level_subset_upper 0 0) _ (observed_hit x))

theorem value_bound : Bounded (value B) := by
  obtain ⟨C,hC⟩ := (isCompact_range B.continuous_factor).isBounded.exists_norm_le
  apply mask_bound
  refine ⟨C,fun σ => ?_⟩
  rw [Complex.norm_real]
  exact hC _ ⟨_,rfl⟩

theorem change_read (V : Reading) :
    Measurable[observed 2 (upper 0 0)] (V.val ∘ B.change) := by
  refine measurable_observed (((measurable_read V).mono (observed_le 2 _) le_rfl).comp
    B.continuous_change.measurable) ?_
  intro σ τ he
  apply dependsOn_of_observed (measurable_read V)
  intro i hi
  simp only [Gate.change,turn,he i hi]

def push : Reading →ₗ[ℂ] Reading where
  toFun V := ⟨fun σ => value B σ * V.val (B.change σ),
    (value_measurable B).mul (change_read B V),
    (value_bound B).mul ((bound_read V).comp B.change)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
