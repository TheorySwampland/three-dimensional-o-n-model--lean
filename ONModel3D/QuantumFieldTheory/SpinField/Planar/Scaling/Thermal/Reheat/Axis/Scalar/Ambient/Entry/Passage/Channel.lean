module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular

/-! Transfer a moving sensor along the common thermal coupling and identify its limit in mean square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage

section

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Key Data Motion Joint vector color spin tests project)
open Equator.Rigid.Special.Report.Mesh (sensorTest cellTests cellTests_eq)
open Root.Gaussian.Read (unitMass channelLaw conversion_limit cell_motion recording)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Recovery.Strong.Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

open FirstZero
open Recovery.Plane.Embedding (vary)

omit [IsProbabilityMeasure ρ] in
include r hS in
theorem mesh_law (n : ℕ) :
    MeasurePreserving (Recovery.Strong.Mesh.field S (fun _ => z n) (a n) ∘ π n)
      ρ (law (XY.freeState (b n)) S (fun _ => z n) (a n)).toMeasure := by
  have hm : MeasurePreserving (Recovery.Strong.Mesh.field S (fun _ => z n) (a n))
      (XY.freeState (b n)).toMeasure (law (XY.freeState (b n)) S (fun _ => z n) (a n)).toMeasure :=
    ⟨(lattice_scaled hS (fun _ => z n) (a n)).1,rfl⟩
  exact hm.comp (r.mesh n)

include r hS h in
theorem moving_test {g : ℕ → RealTest} {f : RealTest}
    (hm : Stress.Shear.Net.Law.Limit.Motion g f) (i : Fin 2) :
    TendstoInMeasure ρ
      (fun n ξ => Recovery.Strong.Mesh.field S (fun _ => z n) (a n) (π n ξ) (componentTest i (g n)))
      atTop (fun ξ => G ξ (componentTest i f)) := by
  let F (n : ℕ) := Recovery.Strong.Mesh.field S (fun _ => z n) (a n) ∘ π n
  let X (n : ℕ) := law (XY.freeState (b n)) S (fun _ => z n) (a n)
  let U (q : RealTest) (ω : Field 2) := ω (componentTest i q)
  let E (n : ℕ) (ω : Field 2) := min 1 (dist (U (g n) ω) (U f ω))
  have hs (q) : Continuous (U q) := continuous_eval_const _
  have he (n) : Measurable (E n) := (continuous_const.min ((hs _).dist (hs f))).measurable
  have hr (n : ℕ) : RegularLaw (X n) := Length.Newton.Reconstruction.law_regular
    (Length.Return.Active.band (b n)) hS _ _
  refine vary (v := fun n ξ => U f (F n ξ)) (r.limit _) (fun n =>
    (he n).comp (mesh_law r hS n).measurable) ?_
  have ht : Tendsto (fun n => ∫ ω, E n ω ∂(X n).toMeasure) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => le_min zero_le_one dist_nonneg)
      (fun n => ?_) (hm.error hr h.field i)
    have hi (q : RealTest) : Integrable (U q) (X n).toMeasure := by
      simpa only [U,pow_one] using integrable_power (hr n).products (componentTest i q) 1
    refine integral_mono_of_nonneg (.of_forall fun _ => le_min zero_le_one dist_nonneg)
      ((hi _).sub (hi _)).abs (.of_forall fun ω => ?_)
    exact (min_le_right _ _).trans_eq (Real.dist_eq _ _)
  refine ht.congr fun n => ?_
  have hp := mesh_law r hS n
  change (∫ ω, E n ω ∂(law (XY.freeState (b n)) S (fun _ => z n) (a n)).toMeasure) = _
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (he n).aestronglyMeasurable]
  rfl

end

section

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Key Data Motion Joint vector color spin tests project)
open Equator.Rigid.Special.Report.Mesh (sensorTest cellTests cellTests_eq)
open Root.Gaussian.Read (unitMass channelLaw conversion_limit cell_motion recording)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Recovery.Strong.Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

variable {η c C : ℝ} (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ}
    (t : Spacing) (ω : Grid.Net.Public H) (u : Response.Test)
    {ℓ : ℕ → ℝ} (hℓ : ∀ᶠ j in atTop, (a j).val * ℓ j = t.val)

def sample (S : LatticeFamily) (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M : ℝ) (t : Spacing) (ω : Grid.Net.Public H) (u : Response.Test)
    (b : Length.Band) (a z : Spacing) (ℓ : ℝ) (σ : SpinConfiguration 2) :
    Data (Grid.Net.Index k M) :=
  vector color (cellTests W H k hk M t ω u (XY.freeState b) (fun _ => z) a ℓ 0)
    (Recovery.Strong.Mesh.field S (fun _ => z) a σ)

def reading (Q : FieldLaw 2) (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M : ℝ) (t : Spacing) (ω : Grid.Net.Public H) (u : Response.Test) :
    Field 2 → Data (Grid.Net.Index k M) :=
  vector color (tests W H k hk M 3 t ω u (unitMass Q t.val) 0)

omit [IsProbabilityMeasure ρ] in
include r hS in
theorem sample_law (n : ℕ) :
    MeasurePreserving (sample S W H k hk M t ω u (b n) (a n) (z n) (ℓ n) ∘ π n)
      ρ (channelLaw W H k hk (M := M) t ω u S (b n) (a n) (z n) (ℓ n)).toMeasure :=
  (Limit.project_preserving _ color
    (cellTests W H k hk M t ω u (XY.freeState (b n)) (fun _ => z n) (a n) (ℓ n) 0)).comp
    (mesh_law r hS n)

omit [IsProbabilityMeasure ρ] in
include r in
theorem reading_law :
    MeasurePreserving (reading Q W H k hk M t ω u ∘ G)
      ρ (project Q color (tests W H k hk M 3 t ω u (unitMass Q t.val) 0)).toMeasure :=
  (Limit.project_preserving _ _ _).comp r.field

include r hS h hg hη hc hC hℓ in
theorem sample_limit (i : Key (Grid.Net.Index k M)) :
    TendstoInMeasure ρ
      (fun n ξ => sample S W H k hk M t ω u (b n) (a n) (z n) (ℓ n) (π n ξ) i)
      atTop (fun ξ => reading Q W H k hk M t ω u (G ξ) i) :=
  moving_test r hS h
    (cell_motion W H k hk t ω u h.fine hℓ
      (conversion_limit h hS hg hη hc hC t.property hℓ) i) (color i)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage
end
