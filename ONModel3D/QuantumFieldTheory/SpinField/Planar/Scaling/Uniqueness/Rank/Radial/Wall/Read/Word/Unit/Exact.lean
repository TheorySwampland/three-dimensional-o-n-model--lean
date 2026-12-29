module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Direction

/-! The calibration is exact once the dipole profile and the direction
of the common sphere are known. Only the placement of the two windows
requires the pulse scale to be small. -/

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

namespace Unit

open Thermal.Dose.Neutral.Fourier (sign)

theorem exact_pair (g : Geometry (normalizedKernel Q) Δ) (hc : Stress.ConformalLaw Q Δ)
    (hp : Planar.Recovery.Layer.Match.Sphere.Positive Q Δ)
    (hv : Realization Q Δ ρ v V) (hm : Collision.HasProducts (normalizedLaw Q))
    (hh : 0 < gain Q)
    (hV : Eigen (magneticExtension (normalizedKernel Q)) Δ e V)
    (hz : ⟪V,vacuum (normalizedKernel Q) Δ⟫_ℝ = 0)
    (hQ : Collision.HasProducts Q) (hg : Valid (Correlation.block H))
    (hx : ∀ z : Plane, Good z → ⟪V,Thermal.Dose.Neutral.Dipole.plain (normalizedKernel Q) Δ z⟫_ℝ =
       2 * radius (z 0 - z 1)^(e-2*Δ) * ⟪V,base (normalizedKernel Q) Δ⟫_ℝ)
    (hu : ⟪V,base (normalizedKernel Q) Δ⟫_ℝ = (1/2:ℝ)^e * ‖ground g e‖)
    (hn : 0 < Outer.strength g e H) (hs : s.val ≤ 1/4) :
    ⟪v,((Outer.calibratedPulse Q g e H).scale Δ e s).value hQ⟫_ℝ = 1 := by
  let b : Spacing := ⟨s.val*4,mul_pos s.property (by norm_num)⟩
  have hb : b.val ≤ 1 := by change s.val*4 ≤ 1; linarith only [hs]
  have ht : quarter.val * b.val = s.val := by
    change (1/4:ℝ) * (s.val*4) = s.val
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  rw [mul_one,overlap g hc hp hv hm hV hz hQ _ hg hb ht]
  exact amount Q g hg hx hu hn ht

theorem eventual (g : Geometry (normalizedKernel Q) Δ) (hc : Stress.ConformalLaw Q Δ)
    (hp : Planar.Recovery.Layer.Match.Sphere.Positive Q Δ)
    (hv : Realization Q Δ ρ v V) (hm : Collision.HasProducts (normalizedLaw Q))
    (hh : 0 < gain Q)
    (hV : Eigen (magneticExtension (normalizedKernel Q)) Δ e V)
    (hz : ⟪V,vacuum (normalizedKernel Q) Δ⟫_ℝ = 0)
    (hu : ⟪V,base (normalizedKernel Q) Δ⟫_ℝ = (1/2:ℝ)^e * ‖ground g e‖)
    {a : ℝ} (hl : Correlation.Level g e a)
    (hW : Spin.Sector (Thermal.Infrared.Pair.centered (normalizedKernel Q) Δ))
    (hf : Channel.Floor (normalizedKernel Q) Δ e) (he : 1 ≤ e) (hd : e < 3)
    (hQ : Collision.HasProducts Q) :
    ∀ᶠ m in atTop, ⟪v,((Outer.calibratedPulse Q g e Outer.seed).chain Δ e m).value hQ⟫_ℝ = 1 := by
  have ha := Outer.seed_windows.inner
  have hg : Valid (Correlation.block Outer.seed) :=
    valid (X := Outer.calibratedPulse Q g e Outer.seed) ha (Outer.seed_support Q g e)
      (by norm_num) (by norm_num)
  filter_upwards [Pulse.mesh_tendsto.eventually_le_const
    (by norm_num : (0:ℝ) < 1/4)] with m ht
  refine exact_pair g hc hp hv hm hh hV hz hQ hg ?_ hu (Outer.strength_pos hl ha) ht
  intro z hgood
  have hq : Thermal.Dose.Neutral.Fourier.charge ![true,false] = 0 := by
    simp [Thermal.Dose.Neutral.Fourier.charge,Thermal.Dose.Neutral.Fourier.sign,
      Fin.sum_univ_two]
  have h := Wedge.Pair.response g hl.vacuum hW hf he (lt_add_one _) hd hV hz hgood hq
  rw [Thermal.Dose.Neutral.Fourier.two hq,Fin.sum_univ_two] at h
  exact h

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
