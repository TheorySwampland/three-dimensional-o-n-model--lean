module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Public
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Lattice.Mixture

/-! Pass to the strong limit of physical entries by averaging the common public readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage

section

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Key Data Joint color spin tests project)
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

open Recovery.Plane.Transport (embed embedded)
open Equator.Rigid.Special.Axis.Divergence.Field (vector_ae entry)
open Equator.Rigid.Special.Pair.Physical (localWindow)
open scoped InnerProductSpace

include r hS h hg hη hc hC hℓ

theorem fixed (h₄ : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (hn : ∀ᶠ n in atTop, 4 ≤ ℓ n)
    (i j : Fin 3) :
    let D := table W H k hk M t Q
    let v := fun n => Equator.Rigid.Special.Axis.Divergence.Field.vector
      (XY.freeState (b n)).toMeasure (Lattice.sample W H k (b n) (ℓ n) M i j ω)
    Tendsto (fun n => embed (r.mesh n) (v n)) atTop (𝓝 (embed r.field
      (Stress.Shear.Net.Law.reading Q (D ω) M (affine D (Grid.entry i j) ω)))) := by
  intro D v
  let Y := Stress.Shear.Net.Law.reading Q (D ω) M (affine D (Grid.entry i j) ω)
  have hQ : Q ∈ family S := ⟨b,a,z,h⟩
  have hd := design hS hg hη hc hC hQ W H k hk hM t 0
  have hf : (fun u => Sensor.table (localWindow W Q t.val) H k hk M 3 t 0 u) = D := by
    unfold D table
    rw [window_eq hS hQ]
  obtain ⟨_,hv⟩ := hd.affine_plan (Grid.entry i j)
  rw [show Sensor.table (localWindow W Q t.val) H k hk M 3 t 0 = D from hf] at hv
  have hy : ⇑(embed r.field Y) =ᵐ[ρ] fun ξ =>
      ordinary Q (D ω) M (affine D (Grid.entry i j) ω) (G ξ) :=
    embedded r.field (hv.reading_ae (h.regularLaw hS) ω)
  have hs := (public_limit r hS h hg hη hc hC W H k hk t ω hℓ h₄ hM hn i j).sqrt
  rw [Real.sqrt_zero] at hs
  rw [tendsto_iff_dist_tendsto_zero]
  refine hs.congr' ?_
  filter_upwards [hn] with n hn
  have hx : ⇑(embed (r.mesh n) (v n)) =ᵐ[ρ] fun ξ =>
      Lattice.sample W H k (b n) (ℓ n) M i j ω (π n ξ) :=
    embedded (r.mesh n) (vector_ae (Lattice.sample_bound W H (b n) h₄ hn hM i j ω).1)
  change _ = dist (embed (r.mesh n) (v n)) (embed r.field Y)
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (embed (r.mesh n) (v n)) (embed r.field Y),hx,hy]
    with ξ he h₁ h₂
  rw [he,Pi.sub_apply,h₁,h₂,Real.inner_apply,sq]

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

open Recovery.Plane.Transport (embed)
open Equator.Rigid.Special.Axis.Divergence.Field (entry)
open Equator.Rigid.Special.Pair.Physical (localWindow)
open scoped InnerProductSpace

include r hS h hg hη hc hC hℓ

theorem mean (h₄ : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (hn : ∀ᶠ n in atTop, 4 ≤ ℓ n)
    (i j : Fin 3) :
    let v := fun n ω => Equator.Rigid.Special.Axis.Divergence.Field.vector
      (XY.freeState (b n)).toMeasure (Lattice.sample W H k (b n) (ℓ n) M i j ω)
    Tendsto (fun n => embed (r.mesh n)
      (Sensor.intensity k t • (∫ ω, v n ω ∂(Grid.Net.law H).toMeasure))) atTop
        (𝓝 (embed r.field (entry Q W H k hk M t 0 i j))) := by
  intro v
  let D := table W H k hk M t Q
  let Y (ω : Grid.Net.Public H) :=
    Stress.Shear.Net.Law.reading Q (D ω) M (affine D (Grid.entry i j) ω)
  let A n ω := embed (r.mesh n) (v n ω)
  let P := (Grid.Net.law H).toMeasure
  have hc₁ : ∀ᶠ n in atTop, AEStronglyMeasurable (A n) P := by
    filter_upwards [hn] with n hn
    have hi : Integrable (v n) P := Lattice.vector_integrable
      (Lattice.measurable_sample W H (b n) k (ℓ n) M i j)
      (Lattice.sample_bound W H (b n) h₄ hn hM i j)
    exact (embed (r.mesh n)).continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hc₂ : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ‖A n ω‖ ≤ Lattice.cost W k M := by
    filter_upwards [hn] with n hn
    refine .of_forall fun ω => ?_
    have hb := Lattice.sample_bound W H (b n) h₄ hn hM i j ω
    rw [show A n ω = embed (r.mesh n) (v n ω) from rfl,LinearIsometry.norm_map]
    exact (Lattice.vector_norm hb.1).trans_le hb.2
  have hc₃ : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 (embed r.field (Y ω))) :=
    .of_forall fun ω => fixed r hS h hg hη hc hC W H k hk t ω hℓ h₄ hM hn i j
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ => Lattice.cost W k M)
    hc₁ hc₂ (integrable_const _) hc₃
  have hQ : Q ∈ family S := ⟨b,a,z,h⟩
  have he : entry Q W H k hk M t 0 i j = Sensor.intensity k t • ∫ ω, Y ω ∂P := by
    unfold Y D table
    rw [window_eq hS hQ]
    rfl
  simp only [A,LinearIsometry.integral_comp_comm] at ht
  simp only [he,map_smul]
  exact ht.const_smul _

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage
end
