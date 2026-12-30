module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Lattice.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Local

/-! Identify the centered root in each public Gaussian design on the common probability space. -/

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

variable {η c C : ℝ} (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ}
    (t : Spacing) (ω : Grid.Net.Public H) (u : Response.Test)
    {ℓ : ℕ → ℝ} (hℓ : ∀ᶠ j in atTop, (a j).val * ℓ j = t.val)

open Root.Gaussian.Read (channel_preserving root_channel)
open Stress.Fixed.Construction.Posterior (Controlled)

def table (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M : ℝ) (t : Spacing) (Q : FieldLaw 2) :=
  Sensor.table (Limit.window W (unitMass Q t.val)) H k hk M 3 t 0

theorem static_center (b : Length.Band) (hS : IsRawField S) (h₄ : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    {a z : Spacing} {ℓ : ℝ} (hl : 4 ≤ ℓ) (he : a.val * ℓ = t.val)
    {c₀ B₀ : ℝ} (hc₀ : 0 < c₀) (hb₀ : 1 ≤ B₀)
    (hP : ∀ y, Controlled (channelLaw W H k hk (M := M) t ω u S b a z ℓ) c₀ B₀ (fun x => x y))
    (Q : FieldLaw 2) (i j : Fin 3) (σ : SpinConfiguration 2) :
    let D := table W H k hk M t Q
    centered (channelLaw W H k hk t ω u S b a z ℓ) (D ω).layout M
      (affine D (Grid.entry i j) ω) (sample S W H k hk M t ω u b a z ℓ σ) =
      Lattice.sample W H k b ℓ M i j ω σ := by
  intro D
  let T := Grid.Net.table W (XY.freeState b) H k ℓ M ω
  let w := affine D (Grid.entry i j) ω
  let P := channelLaw W H k hk (M := M) t ω u S b a z ℓ
  let X := spin T (fun _ => z) a u 0
  have hp := channel_preserving W H k hk (M := M) t ω u hS h₄ hM b a z hl he
  have hr (τ : SpinConfiguration 2) :
      Limit.root P (D ω).layout M w (X τ) = Response.Root.root (XY.freeState b) M w T τ := by
    exact root_channel hp hc₀ hb₀ hP M w τ
  have hx : sample S W H k hk M t ω u b a z ℓ σ = X σ :=
    cellTests_eq W H k hk t ω u hS h₄ hM hl he 0 σ
  change Limit.root P (D ω).layout M w _ - (∫ y, Limit.root P (D ω).layout M w y ∂P.toMeasure) = _
  rw [hx,hr,Limit.integral_of_preserving hp (Limit.measurable_root P (D ω).layout M w)]
  exact congrArg (Response.Root.root (XY.freeState b) M w T σ - ·)
    (integral_congr_ae (.of_forall hr))

def ordinary (Q : FieldLaw 2) {I : Type} [Fintype I] (T : Table I)
    (M : ℝ) (w : Weight I) (η : Field 2) :=
  T.rootRead Q M w η - ∫ τ, T.rootRead Q M w τ ∂Q.toMeasure

theorem field_center (Q : FieldLaw 2) (i j : Fin 3) (η : Field 2) :
    let D := table W H k hk M t Q
    centered (project Q color (tests W H k hk M 3 t ω u (unitMass Q t.val) 0))
      (D ω).layout M (affine D (Grid.entry i j) ω) (reading Q W H k hk M t ω u η) =
      ordinary Q (D ω) M (affine D (Grid.entry i j) ω) η := by
  intro D
  let P := project Q color (tests W H k hk M 3 t ω u (unitMass Q t.val) 0)
  let w := affine D (Grid.entry i j) ω
  have hp : MeasurePreserving (Limit.field (D ω) u) Q.toMeasure P.toMeasure := by
    have hp := Limit.project_preserving Q color (tests W H k hk M 3 t ω u (unitMass Q t.val) 0)
    rw [Limit.tests_eq] at hp
    exact hp
  rw [centered,reading,Limit.tests_eq]
  change Limit.root P (D ω).layout M w (Limit.field (D ω) u η) -
    (∫ y, Limit.root P (D ω).layout M w y ∂P.toMeasure) = _
  rw [Limit.root_field hp,Limit.integral_of_preserving hp
    (Limit.measurable_root P (D ω).layout M w)]
  exact congrArg ((D ω).rootRead Q M w η - ·)
    (integral_congr_ae (.of_forall (Limit.root_field hp M w)))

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

open Recovery.Plane.Transport (embed embedded tendsto_iff)
open Equator.Rigid.Special.Axis.Divergence.Field (vector_ae)

include r hS h hg hη hc hC hℓ

theorem public_limit (h₄ : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (hn : ∀ᶠ n in atTop, 4 ≤ ℓ n)
    (i j : Fin 3) :
    let D := table W H k hk M t Q
    Tendsto (fun n => ∫ ξ, (Lattice.sample W H k (b n) (ℓ n) M i j ω (π n ξ) -
      ordinary Q (D ω) M (affine D (Grid.entry i j) ω) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  intro D
  let u := Root.Gaussian.Read.blank
  have hj := recording W H k hk (M := M) t ω u h hS hg hη hc hC hℓ
  have ht := centered_limit hj
    (sample_law r hS W H k hk (M := M) t ω u (ℓ := ℓ))
    (reading_law r W H k hk (M := M) t ω u)
    (sample_limit r hS h hg hη hc hC W H k hk t ω u hℓ)
    (D ω).layout M (affine D (Grid.entry i j) ω)
  obtain ⟨c₀,B₀,hc₀,hB₀,_,hp⟩ := hj.bounded
  refine ht.congr' ?_
  filter_upwards [hn,hℓ,hp] with n h₁ h₂ h₃
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [Function.comp_apply]
  exact congrArg₂ (fun x y : ℝ => (x-y)^2)
    (static_center W H k hk t ω u (b n) hS h₄ hM h₁ h₂ hc₀ hB₀ h₃ Q i j (π n ξ))
    (field_center W H k hk t ω u Q i j (G ξ))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage
end
