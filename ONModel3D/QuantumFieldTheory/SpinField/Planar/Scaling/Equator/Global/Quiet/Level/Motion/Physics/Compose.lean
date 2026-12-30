module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Geometric.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System

/-! The linear product of the disk and time conjugations acts on
all magnetic vectors by a change of their common plane record. Its
conjugation therefore preserves the real bounded multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space vacuum common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology
open Thermal.Dose.Transport.Physical (Composes inverse inversion scaling inverse_apply)
open Rigid.Special.Axis.Dilation (Speed Space)
open Planar.Recovery.Plane (halfSpace recordSpace future past)

theorem radius_composes {Q : FieldLaw 2} {Δ s : ℝ} (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw Q Δ) (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hs : 0 < s) :
    Composes (LinearIsometry.id : space Q →ₗᵢ[ℂ] space Q) (Path.atRadius hd hc hm hs) := by
  let i := (LinearIsometry.id : space Q →ₗᵢ[ℂ] space Q)
  let d := scale_keeps hd hs
  let k := kelvinChange hc hm
  have h₁ : Composes i d.motion := d.composes fun x => rfl
  have h₂ : Composes i k.act := k.composes fun x => rfl
  have h₃ : Composes i d.symm.motion := d.symm.composes fun x => rfl
  exact h₁.trans (h₂.trans h₃ (q := d.symm.motion.trans k.act) (fun _ => rfl))
    (Path.atRadius_apply hd hc hm hs)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ} {s : ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)

local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)
local notation "Θ" => Dilation.Reality.plane hν (nested_le U hv) (ht.mono_left hu)
local notation "h₀" => common hν hS ha hl hn

include hp hd in
theorem physical_composes (hc' : Conformal (Magnetic.kernel Q) Δ)
    (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    {R : ℝ → Motion (Hilbert hν (nested_le U hv) (ht.mono_left hu))}
    (hR : Space G T R) (h : Speed G T) (κ : ℝ) :
    Composes J (inverse (inversion h) Θ (scaling h) κ) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc').covariance
  obtain ⟨u,hx',hh⟩ := radius_composes hd hf h₀ (Real.exp_pos κ)
  refine ⟨u,fun x => ?_,hh⟩
  have hx := physical_radius r hν hS ha hl hn hu hv ht he hp hd hf K hD hY (Real.exp_pos κ) x
  rw [Corner.mirror_radius hR h (Real.exp_pos κ),Real.log_exp] at hx
  exact hx.trans (congrArg J (hx' x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
