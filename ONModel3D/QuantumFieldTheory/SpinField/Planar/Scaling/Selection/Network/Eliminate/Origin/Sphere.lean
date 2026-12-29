module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.General

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed (Observable)
open Letter.Packet.Field.Radial (System interior exterior inward outward)
open Equator.Rigid (normalizedLaw)
open Recovery.Layer.Match.Sphere (unit)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

/-- All exterior observations are evaluated on the same inner magnetic
vector, including observations which vary with the lattice spacing. -/
def Presents {Ξ : Type*} [MeasurableSpace Ξ] (ν : ProbabilityMeasure Ω) (X : ℕ → Observable)
    (ρ : Measure Ξ) (π : ℕ → Ξ → Ω) (G : Ξ → Field 2) (N : ℕ → ℕ)
    (U : Ultrafilter ℕ) {Q : FieldLaw 2} (P : interior Q 0 unit) : Prop :=
  ∀ Y : Reading ρ (normalizedLaw Q) π G N,
    Tendsto (response ν X Y) (U : Filter ℕ) (𝓝 ⟪P.val,Y.magnetic⟫)

variable {ν : ProbabilityMeasure Ω} {B t Δ : ℝ} {r N : ℕ → ℕ} {X : ∀ i, Wall.Test (r i)}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {Q : FieldLaw 2}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U : Ultrafilter ℕ}

theorem Signed.present [IsProbabilityMeasure ρ] (h : Signed ν (fun i => (X i).val) N B)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) (hr : ∀ᶠ n in atTop, r n < N n)
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hμ : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2)) (s : System Q Δ)
    (ht : 0 < t) (ht' : t < 1/4) (hn : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (q : Recovery.Plane.Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun n => Recovery.Strong.Mesh.field S z (a n))) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ P : interior Q 0 unit, ‖inward s 0 unit P‖ ≤ B ∧
      Presents ν (fun i => (X i).val) ρ π G N U P := by
  obtain ⟨v,hv,hm,he⟩ := represent q.field (fun n => (X n).property.1) hB hU
    (h.estimate hν hB hr hS ha hl hμ ht hn q)
  have hi : v ∈ interior Q 0 unit :=
    Letter.Packet.Field.Radial.support_ae s.regular (fun _ hy => Cube.region_subset_unit ht' hy) hm
  exact ⟨⟨v,hi⟩,(Letter.Packet.Field.Radial.inward_norm s 0 unit _).trans hv,he⟩

variable {P : interior Q 0 unit} {R : Spacing} {Z : ℕ → Observable}

theorem Presents.at_radius (h : Presents ν Z ρ π G N U P)
    (s : System Q Δ) (hr : 1 ≤ R.val) (Y : Reading ρ (normalizedLaw Q) π G N)
    (hy : Y.magnetic ∈ exterior s 0 R) :
    Tendsto (response ν Z Y) (U : Filter ℕ)
      (𝓝 ⟪step Q Δ R.val⁻¹ (inward s 0 unit P),outward s 0 R ⟨Y.magnetic,hy⟩⟫) := by
  let d : Spacing := ⟨R.val⁻¹,inv_pos.mpr R.property⟩
  have hd : unit.val = R.val * d.val := (mul_inv_cancel₀ R.property.ne').symm
  have he := Letter.Packet.Field.Radial.crossed s 0 hd (inv_le_one_of_one_le₀ hr)
    P ⟨Y.magnetic,hy⟩
  have ht := h Y
  rw [show ⟪P.val,Y.magnetic⟫ = _ from he] at ht
  exact ht

theorem Presents.cost (h : Presents ν Z ρ π G N U P)
    (s : System Q Δ) (hr : 1 ≤ R.val) (Y : Reading ρ (normalizedLaw Q) π G N)
    (hy : Y.magnetic ∈ exterior s 0 R)
    {b : ℝ} (hb : Tendsto (response ν Z Y) (U : Filter ℕ) (𝓝 b)) :
    |b| ≤ ‖step Q Δ R.val⁻¹ (inward s 0 unit P)‖ * ‖Y.magnetic‖ := by
  rw [tendsto_nhds_unique hb (h.at_radius s hr Y hy)]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (Letter.Packet.Field.Radial.outward_norm s 0 R _) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin
end
