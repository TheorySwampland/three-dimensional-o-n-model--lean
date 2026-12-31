module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Expect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Rescale

/-! Normalize both readings by the same magnetic unit. The denominator
has a strictly positive limit on every separated tangent pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable)
open Horizon (Scale)
open Truncate.IR (shiftedRead)
open NonGaussian.Bridge.Arm (readCharge)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e : ℝ} {m : Scale ν S hS p Q}
    {W : Ultrafilter ℕ} {v : Point 2} {s : Sequence ν} {K : ℕ}
    {a b z : ℕ → Site} {φ : ℕ → ℕ}

private theorem denominator (r : Bond.Radial Q Δ μ) (hv : v ≠ 0) (hb : ‖v‖ ≤ 1/16)
    (hy : Tendsto (fun i => m.atSite i ∘ ![a i,b i]) atTop (𝓝 ![v+v,v])) :
    ∃ d > (0:ℝ), Tendsto (fun i => m.unit r i^2 *
      readCharge (m.law i) (dipole (a i) (b i))) atTop (𝓝 d) := by
  have hi := (good hv hb).1
  have hn : v+v ≠ v := Matrix.injective_pair_iff_ne.mp hi
  have ht (j : Fin 2) := Tangent.ambient_spin m.base m.mesh r m.heat m.small hi
    (x := fun i => ![a i,b i]) hy ![j,j]
  have hh := (ht 0).add (ht 1)
  have he (j : Fin 2) : r.K 2 ![j,j] ![v+v,v] = radius v ^ (-2*Δ) := by
    have hh := ((m.geometry r).pair j j (v+v) v hn).trans (ite_eq_left rfl)
    rw [add_sub_cancel_right,interaction_radius] at hh
    exact hh
  erw [he 0,he 1] at hh
  have h₀ := radius_pos hv
  refine ⟨radius v ^ (-2*Δ) + radius v ^ (-2*Δ),by positivity,hh.congr' ?_⟩
  filter_upwards [m.rows] with i hi'
  have hr := Truncate.IR.Scale.dipole_test (expect_reader hi' 0) (m.unit r i) (a i) (b i)
  erw [← Heat.Component.reading_eq,← Heat.Component.reading_eq]
  exact hr.symm

theorem ratio (hs : s.Bounds) (hφ : Tendsto φ atTop atTop) (hn : m.n = s.n ∘ φ)
    (hW : (W : Filter ℕ) ≤ atTop)
    (hz : ∀ᶠ i in atTop, z i ∈ box (K*s.n (φ i)))
    (hv : v ≠ 0) (hb : ‖v‖ ≤ 1/16)
    (hy : Tendsto (fun i => m.atSite i ∘ ![a i-z i,b i-z i]) atTop (𝓝 ![v+v,v])) :
    Tendsto (fun i => s.ratio (φ i) (a i) (b i)) W (𝓝 0) := by
  obtain ⟨Δ,e,μ,r,⟨D⟩⟩ := Axial.data m 0
  let l i := shiftedRead (s.l (φ i)) (z i)
  have hβ : m.β = s.β ∘ φ := by
    funext i
    simp only [Horizon.Scale.β,Sequence.β,hn,Function.comp_apply]
  have hμ : m.law = s.law ∘ φ := by
    funext i
    simp only [Horizon.Scale.law,Sequence.law,hn,Function.comp_apply]
  have ht := m.small
  rw [hn] at ht
  obtain ⟨hr,hl⟩ := hs.power m.base hφ m.pos hz ht
  rw [← hβ] at hl
  have hr' : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i) := by rw [hβ]; exact hr
  have h₀ (i) : l i (fun _ => 1) = 0 := by
    have hp := hs.positive (φ i)
    rw [read_cosine] at hp
    simp only [l,shiftedRead,Sequence.l,Truncate.IR.response,outer,Function.comp_apply,
      one_mul,read_cosine,div_self hp.ne',integral_const,probReal_univ,one_smul,sub_self,zero_div]
  have hu := vanishes (m := m) (l := l) (a := fun i => a i-z i) (b := fun i => b i-z i)
    D hW hl hr' h₀ hv hb hy
  obtain ⟨d,hd,hd'⟩ := denominator (m := m) (a := fun i => a i-z i)
    (b := fun i => b i-z i) r hv hb hy
  have h := hu.div (hd'.mono_left hW) hd.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [(hφ.eventually (s.rows m.base)).filter_mono hW] with i hi
  have ht' : m.unit r i ≠ 0 := (Dose.Sphere.unit ..).property.ne'
  rw [Pi.div_apply,mul_div_mul_left _ _ (pow_ne_zero 2 ht'),hμ,Function.comp_apply,
    Truncate.IR.read_shift hi]
  unfold l Sequence.ratio Sequence.l Sequence.pair
  rw [Truncate.IR.response_shift hi,Truncate.IR.response_recenter hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal
end
