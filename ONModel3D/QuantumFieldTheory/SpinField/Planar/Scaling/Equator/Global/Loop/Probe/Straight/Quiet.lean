module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial

/-! The fixed-arm secants and the radial measurements have the same
local limit. The positive central part of the straight cap therefore
vanishes in the order needed by the circular probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open Window.Pulse
open Potential.Radial (armDifference shortfall)
open Front (core mask mask_valid core_mask)
open Potential (Secant)
open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
    {F : Finset Sweep.Site → ℝ} {M T B D K H E : ℝ}
    {g : ℝ → ℝ → ℝ} {b : ℕ → ℝ} {A : Secant ν S p δ}

theorem Expense.quiet (h : Expense F g b) (hs : StripEntropy F M)
    (hr : Potential.Radial.Estimate (arm F) (Tube.reading F) g b B)
    (hlat : A.lattice = Potential.sample (arm F) (Tube.reading F))
    (hL : Window.Pulse.Lattice (arm F) (Tube.reading F) D K H E)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hA : A.Budget) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => Scaling.law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (T : ℝ) : Turn.Quiet F T t := by
  have hP : P ∈ clusterLaws ν S p :=
    ⟨spacing ∘ t,tendsto_exp_neg_atTop_nhds_zero.comp ht,hl⟩
  obtain ⟨k,hk⟩ := exists_nat_ge T
  have hu := hr.limit hlat hL hν hS hp hA ht hl
  have hf := A.orbit_integrable hν hS hp hA hP k
  intro a ha _ ε hε
  have he : 0 < ε/16 := by positivity
  obtain ⟨n,hn,hsmall⟩ := (((Window.arm_tendsto.mono_right nhdsWithin_le_nhds).eventually_le_const
    hε).and ((A.limit_mass hν hS hp hA hP k).eventually_le_const he)).exists
  have hv := Potential.Radial.arm_mem n
  have hi (i : ℕ) : IntegrableOn (A.row t n i) (Potential.band k) := by
    rw [Potential.Radial.row_eq hlat]
    exact integrable hs _ hv _ _
  have hm := (A.row_mass hν hS hp ht hl n k (.of_forall hi)).eventually_le_const he
  refine ⟨Window.arm n/2,⟨half_pos hv.1,(half_le_self hv.1.le).trans hn⟩,?_⟩
  apply h.choose hr.aperture hs hk ha hv.1
    (fun j i => hr.radial _ (hr.aperture.valid j) (t i) k) hf hu hε
  filter_upwards [hm] with i hi'
  have hw := (mass_triangle hf (A.limit_integrable hν hS hp hP n k) (hi i)).trans
    (add_le_add hsmall hi')
  rw [Potential.Radial.row_eq hlat] at hw
  exact hw.trans (by linarith only [hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
