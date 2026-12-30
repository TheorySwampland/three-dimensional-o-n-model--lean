module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Likelihood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Laplace transform of a finite linear combination of spins
is monotone on the positive cone. This controls mean square changes
of exponentials by two ordinary partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config cube cube_integral Weight integrable)
open Equator.Plane (sample)
open Sphere.Probe.Box (axial axial_mono pair_eq ward)
open Current.Twist (transverse_nonneg)
open LayerBridge.Exterior (read continuous_read)
open LeeYang (projection continuous_projection)
open Turn (tilted)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {n : ℕ} {f g h : Site → ℝ} {X Y Z : Config → ℝ}

def finite (n : ℕ) (f : Site → ℝ) (σ : Config) := ∑ i ∈ box n, f i * (σ i).val 0

def ReadsSum (f : Site → ℝ) (X : Config → ℝ) : Prop := ∀ᶠ n in atTop, X = finite n f

theorem finite_projection (n : ℕ) (f : Site → ℝ) (σ : Config) :
    finite n f σ = projection (fun i : ↥(box n) => f i.val) 0 (read (box n) σ) := by
  rw [finite,← sum_coe_sort]
  rfl

theorem finite_continuous (n : ℕ) (f : Site → ℝ) : Continuous (finite n f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (ExternalField.Decay.continuous_coord i 0)

theorem ReadsSum.continuous (hx : ReadsSum f X) : Continuous X := by
  obtain ⟨n,rfl⟩ := hx.exists
  exact finite_continuous n f

theorem ReadsSum.add (hx : ReadsSum f X) (hy : ReadsSum g Y) :
    ReadsSum (f+g) (fun σ => X σ + Y σ) := by
  filter_upwards [hx,hy] with n hn hn'
  funext σ
  simp only [hn,hn',finite,Pi.add_apply,add_mul,sum_add_distrib]

theorem finite_laplace (n : ℕ) (f : Site → ℝ) :
    (∫ σ, Real.exp (finite n f σ) ∂(sample n).toMeasure) =
      Real.exp (Tilt.rise 0 (fun i : ↥(box n) => f i.val)) := by
  let b := fun i : ↥(box n) => f i.val
  have hd : DependsOn (fun σ => Real.exp (finite n f σ)) (box n : Set Site) := by
    intro σ τ h
    exact congrArg Real.exp (sum_congr rfl fun i hi => by rw [h i hi])
  rw [cube_integral (F := fun σ => Real.exp (finite n f σ))
    (Subset.refl _) (finite_continuous n f).rexp hd]
  have he (σ : Config) : Real.exp (finite n f σ) * (cube n).f σ =
      Real.exp (Tilt.rise 0 b) * (tilted (0+b)).f σ := by
    rw [Moment.tilt_law,← mul_assoc,← Real.exp_add,Moment.tilt,add_sub_cancel,
      finite_projection,← Actual.blank_weight]
    rfl
  simp only [Weight.expect,he,integral_const_mul,(tilted (0+b)).one,mul_one]
  rfl

theorem rise_mono {Λ : Finset Site} {a b : ↥Λ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tilt.rise 0 a ≤ Tilt.rise 0 b := by
  have h₁ := axial_mono (a := 0) le_rfl ha (sub_nonneg.mpr hab)
  have h₂ : axial 0 (b-a) = 0 := by rw [ward,pair_eq]; simp
  have h₃ := (h₂.symm.le.trans h₁).trans (Tilt.bounds a (b-a)).1
  simp only [Tilt.rise,add_sub_cancel] at h₃ ⊢
  simp only [zero_add]
  linarith only [h₃]

theorem limit (hν : IsFreeBoundaryState betaChi ν) (hc : Continuous X) :
    Tendsto (fun n => ∫ σ, X σ ∂(sample n).toMeasure) atTop (𝓝 (∫ σ, X σ ∂ν.toMeasure)) := by
  have ht : Tendsto sample atTop (𝓝 ν) :=
    (isFreeBoundaryState_iff_tendsto _ _ (fun _ => PhaseDiagram.XY.aligned)).mp hν
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (.mkOfCompact ⟨X,hc⟩)

theorem mono (hν : IsFreeBoundaryState betaChi ν) (hx : ReadsSum f X) (hy : ReadsSum g Y)
    (hf : 0 ≤ f) (hfg : f ≤ g) :
    (∫ σ, Real.exp (X σ) ∂ν.toMeasure) ≤ ∫ σ, Real.exp (Y σ) ∂ν.toMeasure := by
  refine le_of_tendsto_of_tendsto (limit hν hx.continuous.rexp) (limit hν hy.continuous.rexp) ?_
  filter_upwards [hx,hy] with n hn hn'
  rw [hn,hn',finite_laplace,finite_laplace]
  exact Real.exp_le_exp.mpr (rise_mono (fun _ => hf _) (fun _ => hfg _))

theorem comparison (hν : IsFreeBoundaryState betaChi ν)
    (hx : ReadsSum f X) (hy : ReadsSum g Y) (hz : ReadsSum h Z)
    (hf : 0 ≤ f) (hfg : f ≤ g) (hgh : g ≤ h) :
    (∫ σ, (Real.exp (Y σ) - Real.exp (X σ))^2 ∂ν.toMeasure) ≤
      (∫ σ, Real.exp (Z σ + Z σ) ∂ν.toMeasure) - ∫ σ, Real.exp (X σ + X σ) ∂ν.toMeasure := by
  have h₁ := mono hν (hx.add hx) (hy.add hx) (add_nonneg hf hf) (add_le_add hfg le_rfl)
  have h₂ := mono hν (hy.add hy) (hz.add hz)
    (add_nonneg (hf.trans hfg) (hf.trans hfg)) (add_le_add hgh hgh)
  have hi (u v : Config → ℝ) (hu : Continuous u) (hv : Continuous v) :
      Integrable (fun σ => Real.exp (u σ + v σ)) ν.toMeasure :=
    integrable (hu.add hv).rexp _
  have hxy := hi Y X hy.continuous hx.continuous
  have hxx := hi X X hx.continuous hx.continuous
  have hyy := hi Y Y hy.continuous hy.continuous
  have he (σ : Config) : (Real.exp (Y σ) - Real.exp (X σ))^2 =
      Real.exp (Y σ + Y σ) - 2 * Real.exp (Y σ + X σ) + Real.exp (X σ + X σ) := by
    simp only [Real.exp_add]
    ring
  simp only [he]
  erw [integral_add (hyy.sub (hxy.const_mul 2)) hxx,integral_sub hyy (hxy.const_mul 2),
    integral_const_mul]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace
end
