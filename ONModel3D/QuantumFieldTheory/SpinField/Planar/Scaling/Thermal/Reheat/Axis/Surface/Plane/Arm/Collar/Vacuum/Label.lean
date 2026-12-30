module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Mixing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum.Gap

/-! The labels can be chosen to have nonnegative limits on the common field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Recovery.Relay.Label (clip_nonneg clip_eq)
open Recovery.Plane.Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

theorem labels {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Opening.Expands r)
    (hcorner : Guard.Corner) (hsc : Opening.Buffer.Screens)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (u : I → ℕ → Reading) (f : I → Field 2 → ℝ),
      (∀ j, Reads ρ π G a U Y (u j) (f j) ∧ ∀ φ, 0 ≤ f j φ) ∧
      ∀ᶠ p in mesh U, ∃ g : Law.Words p → I,
        (∀ w v, rest (Law.bits a Y p) w = rest (Law.bits a Y p) v → g w = g v) ∧
        (∀ j w, (u j p.1).wave p w = if g w = j then 1 else 0) ∧
        defect (Scaling.Equator.Plane.data (Surface.sample (β p.1) p.2.1))
          (Law.bits_le a X p) (Law.bits_le a Y p) g ≤ ε := by
  obtain ⟨I,finite,dec,u,hu',hmix⟩ := mixing r hS h ht he hi hcorner hsc hu hoX hbX hXY hε
  choose f hf using fun j => mem_reads (hu' j)
  let v (j : I) (i : ℕ) := mix (fun x _ => Recovery.Relay.Label.clip x) rule_clip.le_one (u j i) (u j i)
  refine ⟨I,finite,dec,v,fun j φ => Recovery.Relay.Label.clip (f j φ),
    fun j => ⟨Collar.Reads.mix rule_clip r.mesh r.field (hf j) (hf j),fun φ => clip_nonneg _⟩,?_⟩
  have hfit : ∀ᶠ p in mesh (U : Filter ℕ), ∀ j, (u j p.1).s ⊆ Patch.total p :=
    eventually_all.mpr fun j => eventually_fit U (u j)
  filter_upwards [hmix,hfit] with p hp hs
  obtain ⟨g,hg,hw,hd⟩ := hp
  refine ⟨g,hg,fun j w => ?_,hd⟩
  rw [mix_wave _ _ _ _ (hs j) (hs j),hw]
  split
  · exact clip_eq zero_le_one le_rfl
  · exact clip_eq le_rfl zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
