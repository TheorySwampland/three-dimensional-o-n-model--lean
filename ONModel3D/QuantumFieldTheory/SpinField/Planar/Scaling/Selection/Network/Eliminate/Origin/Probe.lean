module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! A compact magnetic cylinder outside the unit ball supplies a
bounded exterior reading on the same lattice realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Probe

open MeasureTheory Filter Critical Recovery QFTInfra.Foundation
open Strong.Exterior (Cylinder)
open Strong.Mesh (field)
open Strong.Magnetic (info)
open Recovery.Separation.Transfer (Square)
open Letter.Packet.Field.Plane (remote remote_mem)
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

theorem remote_outside {a : ℕ → Spacing} {N : ℕ → ℕ} {R : Spacing} {t : ℝ}
    (hR : 1 ≤ R.val) (ht : t < 1 / 4)
    (hr : Tendsto (fun n => (a n).val * (N n : ℝ)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, location (a n) ⁻¹' remote 0 R ⊆ (box (N n) : Set Site)ᶜ := by
  obtain ⟨u, htu, hu⟩ := exists_between ht
  filter_upwards [hr.eventually (gt_mem_nhds htu)] with n hn x hx
  intro hbox
  have hc : location (a n) x ∈ Cube.region u := by
    intro j
    have hcoord := (norm_le_pi_norm x j).trans (mem_box_norm.mp hbox)
    rw [Int.norm_eq_abs] at hcoord
    simp only [location, abs_mul, abs_of_pos (a n).property]
    exact (mul_le_mul_of_nonneg_left hcoord (a n).property.le).trans_lt hn
  have hb := Cube.region_subset_unit hu hc
  change R.val < Critical.Interaction.radius (location (a n) x - 0) at hx
  rw [Stress.Geometry.interaction_radius] at hx
  exact ((hR.trans_lt hx).not_ge hb.le)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing} {N : ℕ → ℕ}
    {R : Spacing} {t : ℝ} {X : Field 2 → ℝ}

/-- Read a cylinder in the lattice realization when the preimage of its
region lies outside the designated lattice box. -/
def ofCylinder (hS : IsRawField S)
    (r : Recovery.Plane.Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    {U : Set (Point 2)} (hX : Cylinder U X)
    (hout : ∀ᶠ n in atTop, location (a n) ⁻¹' U ⊆ (box (N n) : Set Site)ᶜ) :
    Reading ρ μ π G N where
  value n := X ∘ field S z (a n)
  bounded n := by
    obtain ⟨M, _, hM⟩ := hX.bounded
    exact ⟨hX.continuous.measurable.comp (r.measurable n), M,
      fun σ => by simpa only [Function.comp_apply, ← Real.norm_eq_abs] using hM (field S z (a n) σ)⟩
  bound := by
    obtain ⟨M, _, hM⟩ := hX.bounded
    exact ⟨M, fun n σ => by
      simpa only [Function.comp_apply, ← Real.norm_eq_abs] using hM (field S z (a n) σ)⟩
  outside := by
    filter_upwards [hout] with n hn
    exact (Strong.Magnetic.local_lattice hS z (a n) hX.measurable).mono hn
  magnetic := (hX.memLp μ.toMeasure).toLp X
  strong := by
    have hs := r.square hX
    have he := r.field.quasiMeasurePreserving.ae_eq_comp (hX.memLp μ.toMeasure).coeFn_toLp
    refine ⟨(memLp_congr_ae he).mpr hs.fixed, hs.varying, hs.limit.congr fun n => ?_⟩
    apply integral_congr_ae
    filter_upwards [he] with ξ hξ
    simp only [Function.comp_apply] at hξ ⊢
    rw [hξ]

def reading (hS : IsRawField S)
    (r : Recovery.Plane.Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hR : 1 ≤ R.val) (ht : t < 1 / 4)
    (hr : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (hX : Cylinder (remote 0 R) X) : Reading ρ μ π G N :=
  ofCylinder hS r hX (remote_outside hR ht hr)

@[simp] theorem reading_value (hS : IsRawField S)
    (r : Recovery.Plane.Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hR : 1 ≤ R.val) (ht : t < 1 / 4)
    (hr : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (hX : Cylinder (remote 0 R) X) (n : ℕ) :
    (reading hS r hR ht hr hX).value n = X ∘ field S z (a n) := rfl

@[simp] theorem reading_magnetic (hS : IsRawField S)
    (r : Recovery.Plane.Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hR : 1 ≤ R.val) (ht : t < 1 / 4)
    (hr : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (hX : Cylinder (remote 0 R) X) :
    (reading hS r hR ht hr hX).magnetic = (hX.memLp μ.toMeasure).toLp X := rfl

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem magnetic_exterior (s : Radial.System Q Δ) (hX : Cylinder (remote 0 R) X) :
    (hX.memLp (normalizedLaw Q).toMeasure).toLp X ∈ Radial.exterior s 0 R := by
  apply (remote_mem s 0 R _).mpr
  have hm : AEStronglyMeasurable[info (remote 0 R)] X (normalizedLaw Q).toMeasure :=
    hX.measurable.stronglyMeasurable.aestronglyMeasurable
  exact hm.congr (hX.memLp _).coeFn_toLp.symm

theorem reading_exterior (s : Radial.System Q Δ) (hS : IsRawField S)
    (r : Recovery.Plane.Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun n => field S z (a n)))
    (hR : 1 ≤ R.val) (ht : t < 1 / 4)
    (hr : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (hX : Cylinder (remote 0 R) X) :
    (reading hS r hR ht hr hX).magnetic ∈ Radial.exterior s 0 R :=
  magnetic_exterior s hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Probe
end
