module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sampled wave kernel and its factorization over the
separating upper record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (Weight Config inter_eq union_eq mem_layer cover_flat ends_disjoint
  record_apart)

variable (β : ℝ)
variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {σ ρ : Config}

/-- Normalization by the two conditional marginals. -/
def scale (n : ℕ) (Z A B : Finset Sweep.Site) (σ : Config) : ℝ :=
  √((cube β n).dens (flat Z) σ /
    ((cube β n).dens (flat Z ∪ flat A) σ * (cube β n).dens (flat Z ∪ flat B) σ))

/-- Conditional wave function relative to the two conditional marginals. -/
def wave (n : ℕ) (Z A B : Finset Sweep.Site) (σ : Config) : ℝ :=
  amp β n (flat (layer n)) σ * scale β n Z A B σ

/-- The same wave function resolved by the record `T`. -/
def kernel (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) (σ : Config) : ℝ :=
  amp β n (flat (layer n) ∪ T) σ * scale β n Z A B σ *
    ((cube β n).dens (flat Z) σ / (cube β n).dens (flat Z ∪ T) σ)

theorem scale_pos (n : ℕ) (Z A B : Finset Sweep.Site) (σ : Config) : 0 < scale β n Z A B σ :=
  Real.sqrt_pos.mpr (div_pos ((cube β n).dens_pos _ _)
    (mul_pos ((cube β n).dens_pos _ _) ((cube β n).dens_pos _ _)))

theorem continuous_scale (n : ℕ) (Z A B : Finset Sweep.Site) : Continuous (scale β n Z A B) :=
  (((cube β n).continuous_dens _).div (((cube β n).continuous_dens _).mul ((cube β n).continuous_dens _))
    fun _ => (mul_pos ((cube β n).dens_pos _ _) ((cube β n).dens_pos _ _)).ne').sqrt

theorem wave_pos (n : ℕ) (Z A B : Finset Sweep.Site) (σ : Config) : 0 < wave β n Z A B σ :=
  mul_pos (amp_pos β _ _ _) (scale_pos β ..)

theorem continuous_wave (n : ℕ) (Z A B : Finset Sweep.Site) : Continuous (wave β n Z A B) :=
  (continuous_amp β _ _).mul (continuous_scale β ..)

theorem kernel_pos (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) (σ : Config) :
    0 < kernel β n Z A B T σ :=
  mul_pos (mul_pos (amp_pos β _ _ _) (scale_pos β ..)) (div_pos ((cube β n).dens_pos _ _)
    ((cube β n).dens_pos _ _))

theorem continuous_kernel (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) :
    Continuous (kernel β n Z A B T) :=
  ((continuous_amp β _ _).mul (continuous_scale β ..)).mul
    (((cube β n).continuous_dens _).div ((cube β n).continuous_dens _) fun _ => ((cube β n).dens_pos _ _).ne')

theorem scale_depends (n : ℕ) (Z A B : Finset Sweep.Site) :
    DependsOn (scale β n Z A B) ((flat Z ∪ flat A ∪ flat B : Finset Site) : Set Site) := by
  intro σ τ h
  have hh (U : Finset Site) (hu : U ⊆ flat Z ∪ flat A ∪ flat B) :
      (cube β n).dens U σ = (cube β n).dens U τ := (cube β n).dens_depends U fun x hx => h x (hu hx)
  rw [scale,scale,hh (flat Z) (by grind),hh (flat Z ∪ flat A) (by grind),
    hh (flat Z ∪ flat B) (by grind)]

theorem scale_sq (n : ℕ) (Z A B : Finset Sweep.Site) (σ : Config) : scale β n Z A B σ ^ 2 =
    (cube β n).dens (flat Z) σ /
      ((cube β n).dens (flat Z ∪ flat A) σ * (cube β n).dens (flat Z ∪ flat B) σ) :=
  Real.sq_sqrt (div_pos ((cube β n).dens_pos _ _)
    (mul_pos ((cube β n).dens_pos _ _) ((cube β n).dens_pos _ _))).le

theorem wave_sq (n : ℕ) (Z A B : Finset Sweep.Site) (σ : Config) :
    wave β n Z A B σ ^ 2 = (cube β n).dens (flat (layer n)) σ * ((cube β n).dens (flat Z) σ /
      ((cube β n).dens (flat Z ∪ flat A) σ * (cube β n).dens (flat Z ∪ flat B) σ)) := by
  rw [wave,mul_pow,← dens_layer β,scale_sq β]

section Record

variable (c : Cut n Z A B T)

include c

theorem log_wave (σ : Config) : Real.log (wave β n Z A B σ ^ 2) =
    (cube β n).info (flat Z ∪ flat A) (flat Z ∪ flat B) σ := by
  have hd := fun S => (cube β n).dens_pos S σ
  rw [wave_sq β,Weight.info,inter_eq (ends_disjoint c),union_eq,← cover_flat c,
    Real.log_mul (hd _).ne' (div_pos (hd _) (mul_pos (hd _) (hd _))).ne',
    Real.log_div (hd _).ne' (mul_pos (hd _) (hd _)).ne',Real.log_mul (hd _).ne' (hd _).ne']
  ring

theorem log_kernel (σ : Config) : Real.log (kernel β n Z A B T σ) =
    (cube β n).info (flat Z ∪ flat A) (flat Z ∪ flat B) σ / 2 +
      (cube β n).info (flat Z ∪ (flat A ∪ flat B)) (flat Z ∪ T) σ := by
  have hd := fun S => (cube β n).dens_pos S σ
  have ha := fun S => amp_pos β n S σ
  have hj : Disjoint (flat A ∪ flat B) T :=
    Finset.disjoint_union_left.mpr (record_apart c).2
  have h₁ : Real.log (scale β n Z A B σ) = (Real.log ((cube β n).dens (flat Z) σ) -
      (Real.log ((cube β n).dens (flat Z ∪ flat A) σ) +
        Real.log ((cube β n).dens (flat Z ∪ flat B) σ))) / 2 := by
    rw [scale,Real.log_sqrt (div_pos (hd _) (mul_pos (hd _) (hd _))).le,
      Real.log_div (hd _).ne' (mul_pos (hd _) (hd _)).ne',Real.log_mul (hd _).ne' (hd _).ne']
  have h₂ : Real.log ((cube β n).dens (flat (layer n)) σ) =
      2 * Real.log (amp β n (flat (layer n)) σ) := by
    rw [dens_layer β,Real.log_pow,Nat.cast_ofNat]
  have h₃ : Real.log ((cube β n).dens (flat (layer n) ∪ T) σ) =
      Real.log (amp β n (flat (layer n) ∪ T) σ) + Real.log (amp β n (flat (layer n)) σ) := by
    rw [dens_amp β Finset.subset_union_left (fun x hx => ?_),Real.log_mul (ha _).ne' (ha _).ne']
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (mem_layer.mp hx).2.ge
    exact (c.positive x hx).le
  rw [kernel,Real.log_mul (mul_pos (ha _) (scale_pos β ..)).ne' (div_pos (hd _) (hd _)).ne',
    Real.log_mul (ha _).ne' (scale_pos β ..).ne',Real.log_div (hd _).ne' (hd _).ne',h₁,
    Weight.info,Weight.info,inter_eq (ends_disjoint c),inter_eq hj,union_eq,union_eq,
    ← Finset.union_assoc,← cover_flat c,h₃,h₂]
  ring

/-- At a fixed value of the record the kernel is a product. -/
theorem kernel_split : ∃ f g : Config → ℝ, Continuous f ∧ Continuous g ∧ (∀ σ, 0 < f σ) ∧
    (∀ σ, 0 < g σ) ∧ DependsOn f ((flat Z ∪ flat A ∪ T : Finset Site) : Set Site) ∧
    DependsOn g ((flat Z ∪ flat B ∪ T : Finset Site) : Set Site) ∧
    ∀ σ, kernel β n Z A B T σ = f σ * g σ := by
  obtain ⟨f,g,hf,hg,pf,pg,df,dg,he⟩ := factor β c
  let D := (cube β n).dens
  have hd (S : Finset Site) (σ : Config) : 0 < D S σ := (cube β n).dens_pos S σ
  have hc (S : Finset Site) : Continuous (D S) := (cube β n).continuous_dens S
  have hh {R S : Finset Site} (h : S ⊆ R) {σ τ : Config} (hs : ∀ x ∈ (R : Set Site), σ x = τ x) :
      D S σ = D S τ := (cube β n).dens_depends S fun x hx => hs x (h hx)
  refine ⟨fun σ => f σ * √(D (flat Z) σ / D (flat Z ∪ flat A) σ) *
      (D (flat Z) σ / D (flat Z ∪ T) σ),fun σ => g σ * √(1 / D (flat Z ∪ flat B) σ),
    (hf.mul (((hc _).div (hc _) fun _ => (hd _ _).ne').sqrt)).mul
      ((hc _).div (hc _) fun _ => (hd _ _).ne'),
    hg.mul ((continuous_const.div (hc _) fun _ => (hd _ _).ne').sqrt),
    fun σ => mul_pos (mul_pos (pf σ) (Real.sqrt_pos.mpr (div_pos (hd _ _) (hd _ _))))
      (div_pos (hd _ _) (hd _ _)),
    fun σ => mul_pos (pg σ) (Real.sqrt_pos.mpr (div_pos one_pos (hd _ _))),?_,?_,?_⟩
  · intro σ τ h
    dsimp only
    rw [df h,hh (S := flat Z) (by grind) h,hh (S := flat Z ∪ flat A) (by grind) h,
      hh (S := flat Z ∪ T) (by grind) h]
  · intro σ τ h
    dsimp only
    rw [dg h,hh (S := flat Z ∪ flat B) (by grind) h]
  intro σ
  have hs : scale β n Z A B σ = √(D (flat Z) σ / D (flat Z ∪ flat A) σ) *
      √(1 / D (flat Z ∪ flat B) σ) := by
    rw [← Real.sqrt_mul (div_pos (hd _ _) (hd _ _)).le,scale]
    refine congrArg Real.sqrt ?_
    rw [div_mul_div_comm,mul_one]
  rw [kernel,he,hs]
  change _ * (D (flat Z) σ / D (flat Z ∪ T) σ) = _
  ring

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
