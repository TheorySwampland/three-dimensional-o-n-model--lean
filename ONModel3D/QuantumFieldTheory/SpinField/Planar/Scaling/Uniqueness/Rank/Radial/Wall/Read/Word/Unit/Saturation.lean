module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Face

/-! Exact field overlaps imply the original lattice saturation with
the required order of the two cofinal choices. Only the bond prediction
needs convergence on the refining filter. -/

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

theorem Calibrated.overlap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q (dimension f Q))
    {l : Filter ℕ} (hk : l ≤ atTop)
    (hv : Calibrated g (candidate f Q) (integrableWords_of_limit h.limit) v)
    (ht : StrongOn hS f h.pos l (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v) :
    let X := (calibratedPulse Q g (candidate f Q) seed).chain (dimension f Q) (candidate f Q)
    ∀ᶠ m in atTop, Tendsto (fun i => Barrier.overlap ν hS f (X m) (u i) (h.pos i)) l
      (𝓝 1) := by
  intro X
  have hy : Shrinks X := (calibratedPulse Q g (candidate f Q) seed).shrinks _
    (seed_support Q g _) (by norm_num)
  have hz := Barrier.sequence (hQ := integrableWords_of_limit h.limit) hν hS hf
    h.strict.tendsto_atTop h.limit hs hy
  filter_upwards [hz,hv.2.2] with m hm hm'
  have ha := ht.inner h.limit.1 hk (from_strong hk hm)
  rw [real_inner_comm,Outer.inner (Outer.germ hv.1 le_rfl),real_inner_comm] at ha
  rw [← hm']
  exact ha.congr fun i => (Barrier.overlap_eq hν hS f (X m) (h.pos i)).symm

theorem saturated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hs : Scales Q (dimension f Q))
    (ha : ∀ u, ∀ h : Realizes ν S f u Q, ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧
      ∃ v : Thermal.Bond.Magnetic Q,
        Calibrated g (candidate f Q) (integrableWords_of_limit h.limit) v ∧
        StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v) :
    Barrier.Saturated ν hS f Q ((calibratedPulse Q g (candidate f Q) seed).chain
      (dimension f Q) (candidate f Q)) := by
  intro u hu ht hl δ hδ
  let h : Realizes ν S f u Q := ⟨ht,hu,hl⟩
  obtain ⟨p,hp,v,hv,hs'⟩ := ha u h
  apply Eventually.frequently
  filter_upwards [hv.overlap hν hS hf h hs hp hs'] with m hm
  exact ((hm.eventually_const_lt (sub_lt_self 1 hδ)).mono
    (fun _ hi => hi.le.trans (le_abs_self _))).frequently.filter_mono hp

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
