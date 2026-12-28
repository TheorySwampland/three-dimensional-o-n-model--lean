module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Configuration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Positive

/-! A single measured dipole gives an energy cutoff at every
radius. Its diagonal heat reading is the singlet four-point
function at one quarter of the heat parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
open Sphere.Power (Leading)
open NonGaussian.Pairing (WordBound)

variable {d : ℝ} {x : Magnetic K Δ}

def Profile (K : Kernel 2) (Δ d : ℝ) (x : Magnetic K Δ) : Prop :=
  Leading (magneticExtension K) Δ (base K Δ) d x

theorem Profile.cutoff (hp : Profile K Δ d x) (h : Geometry K Δ) (ht : 0 < t) (hu : t < 1)
    {b : ℝ} (hb : b < d) :
    shot K Δ t unitAxis ∈ (Band (magneticExtension K) Δ b)ᗮ := by
  have hr : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  have hs : UnitRadius t := ⟨ht,hu.le⟩
  have he : flow (magneticExtension K) Δ (1/2) (centered K Δ ht hu) =
      flow (magneticExtension K) Δ t (base K Δ) := by
    rw [base,flow_centered h hr,flow_centered h hs]
    congr 1
    exact mul_comm _ _
  rw [shot_axis ht hu,← Sphere.Power.orthogonal_iff h.conformal h.bounded hr,
    he,Sphere.Power.orthogonal_iff h.conformal h.bounded hs]
  exact Leading.below h.conformal h.bounded hp hb

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
include h

theorem base_nonzero (hw : WordBound Q) : base r.K Δ ≠ 0 := by
  have hs := Bond.Singlet.weight_pos r hw (by norm_num : (0:ℝ)< (1/2:ℝ)^2) (by norm_num)
  rw [← Bond.Singlet.read_eq r (by norm_num) (by norm_num),
    ← norm_sq r h (by norm_num : (0:ℝ)<1/2) (by norm_num)] at hs
  exact fun he => (sq_pos_iff.mp hs) (norm_eq_zero.mpr he)

theorem profile (hw : WordBound Q)
    (hf : ∀ p, FiniteDimensional ℝ (Band (magneticExtension r.K) Δ p)) :
    ∃ d x, Profile r.K Δ d x :=
  Sphere.Power.leading h.conformal h.bounded hf (base_nonzero r h hw)

theorem read_heat (ht : 0 < t) (hu : t < 1/4) :
    Bond.Singlet.read r.K Δ t =
      ⟪base r.K Δ,flow (magneticExtension r.K) Δ (4*t) (base r.K Δ)⟫_ℝ := by
  have hs : UnitRadius (4*t) := ⟨by positivity,by linarith only [hu]⟩
  rw [← flow_norm_sq h.conformal h.bounded hs,base,flow_centered h hs.sqrt,norm_sq r h,
    mul_pow,Real.sq_sqrt hs.1.le]
  ring_nf

theorem Profile.read {y : Magnetic r.K Δ} (hp : Profile r.K Δ d y) :
    Tendsto (fun t => Bond.Singlet.read r.K Δ t / t^d) (𝓝[>] 0)
      (𝓝 ((4:ℝ)^d * ⟪base r.K Δ,y⟫_ℝ)) := by
  have ht : Tendsto (fun t : ℝ => 4*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ he =>
      mul_pos (by norm_num) he⟩
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h₀.const_mul (4:ℝ)
  refine ((Leading.diagonal hp).comp ht).const_mul ((4:ℝ)^d) |>.congr' ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/4))]
    with t ht
  simp only [Function.comp_apply,read_heat r h ht.1 ht.2,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4)
    ht.1.le]
  have h₄ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) d
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
