module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The exact overlaps determine the exterior vector and its dilation
reading, and give a strictly positive distant dipole test on the same
magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared hiding sample
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open Thermal.Bond.Single
open Stress.Multiple.Expansion.Window
open Thermal.Infrared.Correlation (Plane density density_eq Active)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Stress.Shear.Net.Window (Atom placed radial radial_eq empty_radial)
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Planar.Recovery.Layer.Match.Sphere (Positive)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ}
    {ρ : ℝ} {v : Thermal.Bond.Magnetic Q} {V : space Q Δ}
    {H : Thermal.Infrared.Dipole} {s : Spacing}

open Thermal.Dose.Recovery (candidate)
open Equator.Rigid (Growth normalized_regular)
open Outer (calibratedPulse seed seed_windows seed_support)
open Thermal.Bond (Invariant invariant motion probe direction)
open Barrier.Compact (StrongOn from_strong)

namespace Unit

variable {g : Geometry (normalizedKernel Q) (dimension f Q)}

def Calibrated (g : Geometry (normalizedKernel Q) Δ) (e : ℝ)
    (hQ : Collision.HasProducts Q) (v : Thermal.Bond.Magnetic Q) : Prop :=
  Germ 1 v ∧ ‖v‖ = 1 ∧
    ∀ᶠ m in atTop, ⟪v,((calibratedPulse Q g e seed).chain Δ e m).value hQ⟫_ℝ = 1

theorem Calibrated.face (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hs : Scales Q (dimension f Q))
    (hv : Calibrated g (candidate f Q) (integrableWords_of_limit h.limit) v) :
    Face hs (integrableWords_of_limit h.limit) v ((1/2:ℝ)^(candidate f Q)) := by
  let X := calibratedPulse Q g (candidate f Q) seed
  have hh := seed_windows
  let Y := X.chain (dimension f Q) (candidate f Q)
  have hx := seed_support Q g (candidate f Q)
  obtain ⟨w,hl,hn⟩ := Wall.unit_limit hν hS hf hw h g hh.inner hx
    (by norm_num) (by norm_num)
  have he := Outer.estimate hs hn hl
  have hm : Tendsto (fun m => ⟪(Y m).value (integrableWords_of_limit h.limit),v⟫_ℝ)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv.2.2] with m h'
    exact h'.symm.trans (real_inner_comm ..)
  have hl' := Outer.limit he hv.1 hv.2.1 hm
  have hi := invariant hν hS h.limit.1
  have hy := X.shrinks (Δ := dimension f Q) (candidate f Q) hx (by norm_num)
  have ht := Outer.iterated hν hS hf hw h g hh.inner hh.near hh.origin
  have hm' : ⟪v,motion hi v⟫_ℝ = ((1/2:ℝ)^(candidate f Q))^4 :=
    tendsto_nhds_unique (Outer.transverse he hv.1 hv.2.1 hm hi hy) ht
  obtain ⟨_,hlev⟩ := Outer.level hν hS hf hw h g
  obtain ⟨_,hgro⟩ := Growth.of_twist hν Current.bounded_twist
  have hF := Thermal.Bond.Stationary.factor_pos (hgro.unit hν hS hf h.cluster)
  have hpos : 0 < X.gain := div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) _) (sq_pos_of_pos hF))
    (Outer.strength_pos hlev hh.inner)
  refine ⟨hv.1,hv.2.1,Outer.adjacent hs he hv.1 hv.2.1 hm,fun _ => hm',?_⟩
  exact Outer.oriented hs hlev.pos hv.1 hv.2.1 hl' hi (by norm_num : (0:ℝ) < 27/256)
    hx hh.inner.admissible hpos (hm'.symm ▸ by positivity)

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
