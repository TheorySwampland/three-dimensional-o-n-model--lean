module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Projection.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Subrecord

/-! A bounded angular score with a strong magnetic limit on a
coupling has the corresponding weak field projection. No countable
basis is required of the filter of the angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window Decision Annulus)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Block.Joint (unit_memLp)
open Recovery.Smooth
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)} {hK : IsCompact K} {s t : ℝ}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {D : ι → Set Site} {X : ι → Reading} {y : Field 2 → ℝ}
    {F : Field 2 →ᵇ ℝ}

abbrev Sample (h : Realizes ν S p u Q) (ρ : Measure Ξ) (π : ℕ → Ξ → SpinConfiguration 2)
    (G : Ξ → Field 2) :=
  Recovery.Plane.Realization ρ ν.toMeasure Q π G (Window.normalized h)

def Reads (ρ : Measure Ξ) (π : ℕ → Ξ → SpinConfiguration 2) (G : Ξ → Field 2)
    (l : Filter ι) (j : ι → ℕ) (X : ι → Reading) (y : Field 2 → ℝ) : Prop :=
  Tendsto (fun i => ∫ ξ, (X i (π (j i) ξ) - y (G ξ))^2 ∂ρ) l (𝓝 0)

theorem mean_limit {A : ι → Ξ → ℝ} {B : Ξ → ℝ} (ha : ∀ i, MemLp (A i) 2 ρ)
    (hb : MemLp B 2 ρ)
    (he : Tendsto (fun i => ∫ ξ, (A i ξ - B ξ)^2 ∂ρ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ξ, |A i ξ - B ξ| ∂ρ) l (𝓝 0) := by
  refine Tendsto.mono_left (tendsto_of_seq_tendsto ?_) (tendsto_iff_comap.mp he)
  intro n hn
  have ht := tendsto_comap_iff.mp hn
  exact Block.Joint.mean_of_square (f := A ∘ n) (fun _ => ha _) hb ht

omit [IsProbabilityMeasure ρ] in
theorem pair_limit {A B : ι → Ξ → ℝ} {f g : Ξ → ℝ}
    (ha : ∀ i, MemLp (A i) 2 ρ) (hf : MemLp f 2 ρ)
    (hb : ∀ i, MemLp (B i) 2 ρ) (hg : MemLp g 2 ρ)
    (he : Tendsto (fun i => ∫ ξ, (A i ξ - f ξ)^2 ∂ρ) l (𝓝 0))
    (ht : Tendsto (fun i => ∫ ξ, (B i ξ - g ξ)^2 ∂ρ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ξ, A i ξ * B i ξ ∂ρ) l (𝓝 (∫ ξ, f ξ * g ξ ∂ρ)) := by
  refine Tendsto.mono_left (tendsto_of_seq_tendsto ?_)
    (le_inf (tendsto_iff_comap.mp he) (tendsto_iff_comap.mp ht))
  intro n hn
  have h₁ := tendsto_comap_iff.mp (hn.mono_right inf_le_left)
  have h₂ := tendsto_comap_iff.mp (hn.mono_right inf_le_right)
  exact Recovery.Plane.pairing (F := A ∘ n) (G := B ∘ n) ⟨hf,fun _ => ha _,h₁⟩ ⟨hg,fun _ => hb _,h₂⟩

theorem score_reads (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (F : Field 2 →ᵇ ℝ) :
    Reads ρ π G l j (score h F ∘ j) F :=
  (coupled_score h hν hS (fun n => (r.mesh n).measurable) (fun n => (r.mesh n).map_eq)
    r.field.measurable r.field.map_eq r.limit F).comp hj

theorem Reads.projects (he : Reads ρ π G l j X y) (r : Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ i, Valid (X i)) (hy : Measurable y) (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) :
    ProjectsField h l j X y := by
  refine ⟨hy,hb,fun F => ?_⟩
  have hf (f : Ξ → Field 2) (hh : Measurable f) : MemLp (⇑F ∘ f) 2 ρ :=
    .of_bound (F.continuous.measurable.comp hh).aestronglyMeasurable ‖F‖
      (.of_forall fun _ => F.norm_coe_le_norm _)
  have hp (i) := (r.mesh (j i)).measurable
  have hm (i) := (r.measurable (j i)).comp (hp i)
  have hu := pair_limit (A := fun i => score h F (j i) ∘ π (j i)) (f := ⇑F ∘ G)
    (B := fun i => X i ∘ π (j i)) (g := y ∘ G)
    (fun i => hf _ (hm i)) (hf G r.field.measurable)
    (fun i => unit_memLp ((hx i).1.comp (hp i)) (fun _ => (hx i).2 _))
    (unit_memLp (hy.comp r.field.measurable) (fun _ => hb _)) (score_reads r hν hS hj F) he
  rw [← r.field.map_eq,integral_map (f := fun ω => F ω * y ω) r.field.measurable.aemeasurable
    (F.continuous.measurable.mul hy).aestronglyMeasurable]
  refine hu.congr fun i => ?_
  have hv : ρ.map (π (j i)) = vacuum := (r.mesh _).map_eq.trans
    (congrArg ProbabilityMeasure.toMeasure
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi))
  rw [← hv]
  exact (integral_map (f := fun σ => F (Window.normalized h (j i) σ) * X i σ)
    (hp i).aemeasurable
    ((F.continuous.measurable.comp (r.measurable _)).mul (hx i).1).aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
