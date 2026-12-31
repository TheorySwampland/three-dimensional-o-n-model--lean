module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Reflection
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Lift
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Primary
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Coupling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! The single point and its centered difference have the same scalar
unit. The exact insertion and vacuum factors reduce them to the two
vectors whose low spectral bands vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction (Kernel)
open Planar.Stress Planar.Stress.Geometry
open Insertion.Radial (flow)
open Dose.Leg
open Dose.Leg.Insert (site site_radius)
open Dose.Neutral.Dipole (vacuum base)
open Dose.Recovery (candidate)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open NonGaussian (betaChi)
open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d c : ℝ} {K : Kernel 2}
    {ν : Bond.State} {S : LatticeFamily} {f : RealTest}

def residual (i : Fin 3) (x : Magnetic K Δ) (d c : ℝ) (b : Bool) :=
  remainder i (Insert.prepare K Δ d i ((1/2:ℝ)^d • x)) d c b

def signal (v : Magnetic K Δ) (t : ℝ) : Magnetic K Δ :=
  (Kelvin.normal Δ)⁻¹ • flow (magneticExtension K) Δ t v

def signedPoint (x : Magnetic K Δ) (t : Spacing) (i : Fin 3) (b : Bool) :=
  (Kelvin.normal Δ)⁻¹ • point K Δ t (radius_signed i b) x

theorem signed_identity (r : Bond.Radial Q Δ μ) (g : Geometry r.K Δ)
    (hw : NonGaussian.Pairing.WordBound Q) (t : Spacing) (i : Fin 3)
    (x : Magnetic r.K Δ) (hx : flip r.K Δ (pair i).1 x = x)
    (d c : ℝ) (b : Bool) :
    let u := x - coefficient Δ d c b • vacuum r.K Δ
    let F := signedPoint u t i
    (if b then (1/2:ℝ) • (F true - F false) else F true) =
      signal (residual i x d c b) (ratio t).val := by
  intro u F
  let j := (pair i).1
  have hu : flip r.K Δ j u = u := by
    rw [show u = x - coefficient Δ d c b • vacuum r.K Δ from rfl,map_sub,map_smul,
      vacuum_fixed g,show flip r.K Δ j x = x from hx]
  let v := Insert.prepare r.K Δ d i ((1/2:ℝ)^d • x) -
    coefficient Δ d c b • pole r.K Δ (site i)
  have hp : ((1/2:ℝ)^Δ)⁻¹ • Insert.action r.K Δ (site_radius i) u = v :=
    corrected r g hw i d (coefficient Δ d c b) x
  have hn : ((1/2:ℝ)^Δ)⁻¹ • Insert.action r.K Δ (radius_signed i false) u =
      flip r.K Δ j v := by
    rw [← hp,map_smul,flip_action r g hw i j (pair_ne i).1,hu]
  have h₁ : F true = signal v (ratio t).val := by
    change (Kelvin.normal Δ)⁻¹ • flow _ _ _
      (((1/2:ℝ)^Δ)⁻¹ • Insert.action r.K Δ (site_radius i) u) = _
    rw [hp]
    rfl
  have h₂ : F false = signal (flip r.K Δ j v) (ratio t).val := by
    unfold F signedPoint point
    rw [hn]
    rfl
  rw [h₁,h₂]
  change (if b then (1/2:ℝ) • (signal v (ratio t).val - signal (flip r.K Δ j v) (ratio t).val)
    else signal v (ratio t).val) = signal (if b then deviation j v else v) (ratio t).val
  split
  · simp only [signal,deviation,map_smul,map_sub]
    module
  · rfl

def rate (v : Magnetic K Δ) (b : Bool) (n : ℕ) :=
  ‖signal v (2/(n:ℝ))‖ / (n:ℝ)^(-degree Δ b)

theorem rate_zero (v : Magnetic K Δ) (b : Bool)
    (hv : Tendsto (fun t => normalized (magneticExtension K) Δ (degree Δ b) t v)
      (𝓝[>] 0) (𝓝 0)) : Tendsto (rate v b) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact show (0:ℝ) < 2/n by positivity
  let p := degree Δ b
  have hm := (hv.comp ht).norm.const_mul ((Kelvin.normal Δ)⁻¹ * (2:ℝ)^p)
  rw [norm_zero,mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := Kelvin.normal_pos Δ
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change (Kelvin.normal Δ)⁻¹ * (2:ℝ)^p *
    ‖((2/(n:ℝ))^p)⁻¹ • flow (magneticExtension K) Δ (2/n) v‖ =
    ‖(Kelvin.normal Δ)⁻¹ • flow (magneticExtension K) Δ (2/n) v‖ / (n:ℝ)^(-p)
  rw [norm_smul_of_nonneg (by positivity),norm_smul_of_nonneg (by positivity),
    Real.div_rpow (by norm_num) hn'.le,Real.rpow_neg hn'.le]
  have hp₂ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) p
  field_simp

def initialCoefficient (g : Geometry K Δ) (d : ℝ) :=
  (1/2:ℝ)^d * ⟪Unit.epsilon g d,base K Δ⟫_ℝ

theorem initial_pos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    0 < initialCoefficient g (candidate f Q) :=
  mul_pos (by positivity) (Unit.coupling hν hS hf hQ g).1

theorem rate_primary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) (i : Fin 3) (b : Bool) :
    let e := candidate f Q
    Tendsto (rate (residual i (Unit.epsilon g e) e (initialCoefficient g e) b) b) atTop (𝓝 0) := by
  let e := candidate f Q
  obtain ⟨_,r,hr,_,y,hy,_⟩ := Primary.primary hν hS hf hQ
  suffices ∀ h : Geometry r.K (dimension f Q),
      Tendsto (rate (residual i (Unit.epsilon h e) e (initialCoefficient h e) b) b) atTop (𝓝 0) by
    rw [hr] at this
    exact this g
  intro h
  have ho := Infrared.Wedge.Kernel.scaled_orthogonal
    (Equator.Rigid.cluster_orthogonal hν hS hQ.1) r.unit.val
  obtain ⟨_,_,_,_,_,hc,_⟩ := hy.coupling h ho
  rw [initialCoefficient,Unit.visible hy h,hc]
  exact rate_zero _ b (radial_limit r h hν hS hf hQ hr rfl hy ((1/2:ℝ)^e) i b)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
