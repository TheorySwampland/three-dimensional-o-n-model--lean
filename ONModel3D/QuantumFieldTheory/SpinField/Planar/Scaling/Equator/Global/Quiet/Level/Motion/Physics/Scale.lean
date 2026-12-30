module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual

/-! On the magnetic subspace the dilation group of the physical
future cone acts by rescaling every test of the original law. -/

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
open Rigid.Special.Axis.Dilation (Speed Space)
open Thermal.Dose.Transport.Physical (inversion scaling disk_dilate disc_disk)
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)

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

include hp hc in
theorem physical_square (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    {R : ℝ → Motion (Hilbert hν (nested_le U hv) (ht.mono_left hu))}
    (hR : Space G T R) (h : Speed G T) (hs : 0 < s) (x : space Q) :
    scaling h (2 * Real.log s) (J x) = J ((scale_keeps hd (sq_pos_of_pos hs)).act x) := by
  let y := Path.atRadius hd hc h₀ one_pos x
  have h₁ := physical_radius r hν hS ha hl hn hu hv ht he hp hd hc K hD hY one_pos y
  have h₂ := physical_radius r hν hS ha hl hn hu hv ht he hp hd hc K hD hY hs y
  have hy : Path.atRadius hd hc h₀ one_pos y = x := by
    have h' := radius_product hd hc h₀ one_pos x
    simpa only [one_pow,scale_one hd] using h'
  rw [hy,Corner.mirror_radius hR h one_pos,Real.log_one,mul_zero,(scaling h).zero] at h₁
  change (inversion h).act ((Θ).act (J y)) = J x at h₁
  rw [Corner.mirror_radius hR h hs,h₁] at h₂
  exact h₂.trans (congrArg J (radius_product hd hc h₀ hs x))

include hp in
theorem physical_scaling (hc' : Conformal (Magnetic.kernel Q) Δ)
    (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    {R : ℝ → Motion (Hilbert hν (nested_le U hv) (ht.mono_left hu))}
    (hR : Space G T R) (h : Speed G T) (hs : 0 < s) (x : space Q) :
    scaling h (Real.log s) (J x) = J ((scale_keeps hd hs).act x) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc').covariance
  obtain ⟨b,hb,rfl⟩ : ∃ b : ℝ, 0 < b ∧ b^2 = s :=
    ⟨Real.sqrt s,Real.sqrt_pos.mpr hs,Real.sq_sqrt hs.le⟩
  rw [Real.log_pow,Nat.cast_ofNat]
  exact physical_square r hν hS ha hl hn hu hv ht he hp hd hf K hD hY hR h hb x

include hp in
theorem physical_dilation (hc' : Conformal (Magnetic.kernel Q) Δ)
    (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G) (hs : 0 < s) :
    ∃ u : Motion (Hilbert hν (nested_le U hv) (ht.mono_left hu)),
      u (G).vacuum = (G).vacuum ∧ (∀ x, u (J x) = J ((scale_keeps hd hs).act x)) ∧
      ∀ b : ℝ, 0 < b → conjugate u (planeNet (G).net (Metric.ball 0 b)) =
        planeNet (G).net (Metric.ball 0 (s*b)) := by
  obtain ⟨R,hR⟩ := Dilation.physical_space hν hS ha hl hn hu hv ht he K
  obtain ⟨h,-⟩ := Dilation.physical_dilates hν hS ha hl hn hu hv ht he K hD hY
  refine ⟨scaling h (Real.log s),unitary_vacuum _ _ _,
    physical_scaling r hν hS ha hl hn hu hv ht he hp hd hc' K hD hY hR h hs,fun b _ => ?_⟩
  have g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have hN (b : ℝ) : planeNet (G).net (Metric.ball 0 b) = Thermal.Dose.Transport.Physical.disk G b :=
    (g.plane Metric.isOpen_ball).trans (disc_disk hν hS ha hl hn hu hv ht he b)
  rw [hN,hN,disk_dilate h hR,Real.exp_log hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
