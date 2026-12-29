module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Summit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Hankel

/-! Sample the physical inverse orbit on one dyadic ladder. Its entire
range lies in the same finite band and the norm estimate has unit
constant when the original lattice direction is normalized. -/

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

open Stress.Insertion.Radial (Backward Band)
open Thermal.Infrared
open Thermal.Infrared.Correlation (tick tick_unit)
open Equator.Rigid (Measured)
open Equator.Law (dimension)

def clock (k : ℕ) : Spacing := ⟨tick k,(tick_unit k).1⟩

theorem backward_dyadic {G : ScalarStressKernel 2 (Fin 2)}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ ρ))
    {X : ℝ → Space G Δ} (hX : Backward G Δ ρ X) :
    Wedge.Inverse G Δ ρ ρ (X 1) tick (fun j => X (tick j)) := by
  refine ⟨tick_unit,?_,hf,?_,fun j => hX.restore (tick_unit j),‖X 1‖,?_⟩
  · exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ)<2)).inv_tendsto_atTop
  · intro j
    exact ⟨_,hX.shift (tick_unit j),congrArg X (one_mul _)⟩
  intro j
  have hp := (tick_unit j).1
  rw [norm_smul_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine (mul_le_mul_of_nonneg_left (hX.sharp hc hb (tick_unit j))
    (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [Real.rpow_neg hp.le,mul_comm _ (_⁻¹),mul_inv_cancel_left₀
    (Real.rpow_pos_of_pos hp _).ne']

theorem dyadic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (hK : 0 < K) (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    {x : space Q (dimension f Q)} (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v) :
    ∃ X : ℕ → space Q (dimension f Q),
      Wedge.Inverse (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ ρ x tick X ∧
      ∀ j, Reader ν hS f h.pos p sc (clock j) (X j) := by
  obtain ⟨Z,hZ,rfl,hR⟩ := inverse hν hS hf hw h hk sc hK hm hx hv
  obtain ⟨hg,hb,_⟩ := Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster
  exact ⟨_,backward_dyadic hg.conformal hg.bounded (hb ρ) hZ,
    fun j => (hR _ (tick_unit j)).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
