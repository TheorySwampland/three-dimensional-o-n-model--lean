module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Use the odd channel and the angular insertion at the measured spin
law. Both the critical floor and the radial representative refer to the
same normalized kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Thermal.Infrared
open Thermal.Infrared.Correlation (tick tick_unit)
open Equator.Rigid (Measured Growth normalized_regular)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Thermal.Dose.Leg (Geometry)

open Thermal.Bond.Stationary (spinLaw)
open Stress.Insertion.Radial (Band)

theorem floor_source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hp : ρ ≤ candidate f Q + 1/1000) :
    ∀ (g : Geometry (normalizedKernel Q) (dimension f Q))
        (x : space Q (dimension f Q)) (X : ℕ → space Q (dimension f Q)),
      Wedge.Source g (candidate f Q) ρ x ρ tick X →
      x ∈ Band (magneticExtension (normalizedKernel Q)) (dimension f Q) (candidate f Q) ∧
        (⟪x,Channel.ground g (candidate f Q)⟫_ℝ = 0 → x = 0) := by
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hf h.cluster
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hu,ha,_⟩ := hg.calibrated hν hS hf h.cluster hs
  obtain ⟨_,r,hr,hx,_⟩ := Thermal.Dose.Recovery.spectral hν hS hf hw h.cluster
  rw [hr] at hx
  have hP : spinLaw Q ∈ Thermal.Reheat.family S :=
    ⟨_,_,_,Thermal.Bond.Stationary.row hν hS hf h ha⟩
  have ht := Thermal.Bond.Stationary.spin_scales ha hs
  have hk := Thermal.Bond.Stationary.kernel hν hS hf h.cluster ha
  have hc' := Equator.Rigid.normalized_conformal hc
  have hlow : 1/2 < dimension f Q := by linarith only [hl,hg.gap]
  have hhigh : dimension f Q ≤ 3/4 := by linarith only [hu,hg.gap]
  obtain ⟨_,he,_,hc₀,_,_,hb⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  unfold space
  rw [← hk] at hc' hx ⊢
  intro g x X H
  obtain ⟨_,hz⟩ := hx
  have hl' := Outer.bottom_eq g hz (Channel.automatic hS hP ht hlow.le hc').sup
  have hf' := Transit.full hb he hc₀ hS hP ht hlow hhigh hc'
  rw [← hl'] at hp H ⊢
  exact Wedge.Source.endpoint H hS hP ht hlow hhigh hc' hf' hp

variable {g : Geometry (normalizedKernel Q) (dimension f Q)}

theorem expose (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hp : ρ ≤ candidate f Q + 1/1000)
    (hK : 0 < K) (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    (hl : Leg ν hS f Q h.pos g) :
    ∃ v : Magnetic Q, ∃ x : space Q (dimension f Q),
      Realization Q (dimension f Q) (candidate f Q) v x ∧
      ⟪x,Channel.ground g (candidate f Q)⟫_ℝ ≠ 0 ∧
      StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v := by
  obtain ⟨_,_,_,_,_,he⟩ := Thermal.Dose.Recovery.spectral hν hS hf hw h.cluster
  have hr : ρ < 3 := by linarith only [hp,he.trans_le (min_le_right _ _)]
  obtain ⟨v,x,hx,hv⟩ := record hν hS hf hw h hk hρ hr hK hm
  obtain ⟨X,hX⟩ := source hν hS hf hw h hk hK hm hx hv hl
  obtain ⟨hb,hn⟩ := floor_source hν hS hf hw h hp g x X hX
  refine ⟨v,x,⟨hx.wall,hx.inside,hx.norm,hx.radial,hx.represents,hb⟩,fun h₀ => ?_,hv⟩
  exact (norm_ne_zero_iff.mp (hx.radial.trans_ne one_ne_zero)) (hn h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
