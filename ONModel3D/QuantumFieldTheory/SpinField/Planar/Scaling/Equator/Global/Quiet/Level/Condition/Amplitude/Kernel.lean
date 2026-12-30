module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Kernel
import Mathlib.Tactic.Ring

/-! Normalize the field amplitude by the two conditional marginals.
Resolving by the separating upper record gives a positive product,
whose logarithm is the sum of two information densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight mem_layer inter_eq union_eq flat_disjoint cover_flat
  ends_disjoint record_apart)
open scoped Topology

variable {n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ}

/-- Normalization by the two conditional marginals. -/
def scale (Z A B : Finset Sweep.Site) (σ : Config) : ℝ :=
  √(u.law.dens (flat Z) σ /
    (u.law.dens (flat Z ∪ flat A) σ * u.law.dens (flat Z ∪ flat B) σ))

/-- Conditional wave function relative to the two conditional marginals. -/
def wave (Z A B : Finset Sweep.Site) (σ : Config) : ℝ :=
  amp u (flat (layer n)) σ * scale u Z A B σ

/-- The same wave function resolved by the record `T`. -/
def kernel (Z A B : Finset Sweep.Site) (T : Finset Site) (σ : Config) : ℝ :=
  amp u (flat (layer n) ∪ T) σ * scale u Z A B σ *
    (u.law.dens (flat Z) σ / u.law.dens (flat Z ∪ T) σ)

theorem scale_pos (Z A B : Finset Sweep.Site) (σ : Config) : 0 < scale u Z A B σ :=
  Real.sqrt_pos.mpr (div_pos (u.law.dens_pos _ _)
    (mul_pos (u.law.dens_pos _ _) (u.law.dens_pos _ _)))

theorem continuous_scale (Z A B : Finset Sweep.Site) : Continuous (scale u Z A B) :=
  ((u.law.continuous_dens _).div ((u.law.continuous_dens _).mul (u.law.continuous_dens _))
    fun _ => (mul_pos (u.law.dens_pos _ _) (u.law.dens_pos _ _)).ne').sqrt

theorem wave_pos (Z A B : Finset Sweep.Site) (σ : Config) : 0 < wave u Z A B σ :=
  mul_pos (amp_pos _ _ _) (scale_pos ..)

theorem continuous_wave (Z A B : Finset Sweep.Site) : Continuous (wave u Z A B) :=
  (continuous_amp _ _).mul (continuous_scale ..)

theorem kernel_pos (Z A B : Finset Sweep.Site) (T : Finset Site) (σ : Config) :
    0 < kernel u Z A B T σ :=
  mul_pos (mul_pos (amp_pos _ _ _) (scale_pos ..)) (div_pos (u.law.dens_pos _ _)
    (u.law.dens_pos _ _))

theorem continuous_kernel (Z A B : Finset Sweep.Site) (T : Finset Site) :
    Continuous (kernel u Z A B T) :=
  ((continuous_amp _ _).mul (continuous_scale ..)).mul
    ((u.law.continuous_dens _).div (u.law.continuous_dens _) fun _ => (u.law.dens_pos _ _).ne')

theorem scale_depends (Z A B : Finset Sweep.Site) :
    DependsOn (scale u Z A B) ((flat Z ∪ flat A ∪ flat B : Finset Site) : Set Site) := by
  intro σ τ h
  have hh (U : Finset Site) (hu : U ⊆ flat Z ∪ flat A ∪ flat B) :
      u.law.dens U σ = u.law.dens U τ := u.law.dens_depends U fun x hx => h x (hu hx)
  rw [scale,scale,hh (flat Z) (by grind),hh (flat Z ∪ flat A) (by grind),
    hh (flat Z ∪ flat B) (by grind)]

theorem scale_sq (Z A B : Finset Sweep.Site) (σ : Config) : scale u Z A B σ ^ 2 =
    u.law.dens (flat Z) σ /
      (u.law.dens (flat Z ∪ flat A) σ * u.law.dens (flat Z ∪ flat B) σ) :=
  Real.sq_sqrt (div_pos (u.law.dens_pos _ _)
    (mul_pos (u.law.dens_pos _ _) (u.law.dens_pos _ _))).le

theorem wave_sq (Z A B : Finset Sweep.Site) (σ : Config) :
    wave u Z A B σ ^ 2 = u.law.dens (flat (layer n)) σ * (u.law.dens (flat Z) σ /
      (u.law.dens (flat Z ∪ flat A) σ * u.law.dens (flat Z ∪ flat B) σ)) := by
  rw [wave,mul_pow,← dens_layer,scale_sq]

section Record

variable (c : Equator.Prior.Cut n Z A B T)

include c

theorem log_wave (σ : Config) : Real.log (wave u Z A B σ ^ 2) =
    u.law.info (flat Z ∪ flat A) (flat Z ∪ flat B) σ := by
  have hd := fun S => u.law.dens_pos S σ
  rw [wave_sq,Weight.info,inter_eq (ends_disjoint c),union_eq,← cover_flat c,
    Real.log_mul (hd _).ne' (div_pos (hd _) (mul_pos (hd _) (hd _))).ne',
    Real.log_div (hd _).ne' (mul_pos (hd _) (hd _)).ne',Real.log_mul (hd _).ne' (hd _).ne']
  ring

theorem log_kernel (σ : Config) : Real.log (kernel u Z A B T σ) =
    u.law.info (flat Z ∪ flat A) (flat Z ∪ flat B) σ / 2 +
      u.law.info (flat Z ∪ (flat A ∪ flat B)) (flat Z ∪ T) σ := by
  have hd := fun S => u.law.dens_pos S σ
  have ha := fun S => amp_pos u S σ
  have hj : Disjoint (flat A ∪ flat B) T :=
    Finset.disjoint_union_left.mpr (record_apart c).2
  have h₁ : Real.log (scale u Z A B σ) = (Real.log (u.law.dens (flat Z) σ) -
      (Real.log (u.law.dens (flat Z ∪ flat A) σ) +
        Real.log (u.law.dens (flat Z ∪ flat B) σ))) / 2 := by
    rw [scale,Real.log_sqrt (div_pos (hd _) (mul_pos (hd _) (hd _))).le,
      Real.log_div (hd _).ne' (mul_pos (hd _) (hd _)).ne',Real.log_mul (hd _).ne' (hd _).ne']
  have h₂ : Real.log (u.law.dens (flat (layer n)) σ) =
      2 * Real.log (amp u (flat (layer n)) σ) := by
    rw [dens_layer,Real.log_pow,Nat.cast_ofNat]
  have h₃ : Real.log (u.law.dens (flat (layer n) ∪ T) σ) =
      Real.log (amp u (flat (layer n) ∪ T) σ) + Real.log (amp u (flat (layer n)) σ) := by
    rw [dens_amp u Finset.subset_union_left (fun x hx => ?_),Real.log_mul (ha _).ne' (ha _).ne']
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (mem_layer.mp hx).2.ge
    exact (c.positive x hx).le
  rw [kernel,Real.log_mul (mul_pos (ha _) (scale_pos ..)).ne' (div_pos (hd _) (hd _)).ne',
    Real.log_mul (ha _).ne' (scale_pos ..).ne',Real.log_div (hd _).ne' (hd _).ne',h₁,
    Weight.info,Weight.info,inter_eq (ends_disjoint c),inter_eq hj,union_eq,union_eq,
    ← Finset.union_assoc,← cover_flat c,h₃,h₂]
  ring

/-- At a fixed value of the record the kernel is a product. -/
theorem kernel_split : ∃ f g : Config → ℝ, Continuous f ∧ Continuous g ∧ (∀ σ, 0 < f σ) ∧
    (∀ σ, 0 < g σ) ∧ DependsOn f ((flat Z ∪ flat A ∪ T : Finset Site) : Set Site) ∧
    DependsOn g ((flat Z ∪ flat B ∪ T : Finset Site) : Set Site) ∧
    ∀ σ, kernel u Z A B T σ = f σ * g σ := by
  obtain ⟨f,g,hf,hg,pf,pg,df,dg,he⟩ := factor u c
  let D := u.law.dens
  have hd (S : Finset Site) (σ : Config) : 0 < D S σ := u.law.dens_pos S σ
  have hc (S : Finset Site) : Continuous (D S) := u.law.continuous_dens S
  have hh {R S : Finset Site} (h : S ⊆ R) {σ τ : Config} (hs : ∀ x ∈ (R : Set Site), σ x = τ x) :
      D S σ = D S τ := u.law.dens_depends S fun x hx => hs x (h hx)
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
  have hs : scale u Z A B σ = √(D (flat Z) σ / D (flat Z ∪ flat A) σ) *
      √(1 / D (flat Z ∪ flat B) σ) := by
    rw [← Real.sqrt_mul (div_pos (hd _ _) (hd _ _)).le,scale]
    refine congrArg Real.sqrt ?_
    rw [div_mul_div_comm,mul_one]
  rw [kernel,he,hs]
  change _ * (D (flat Z) σ / D (flat Z ∪ T) σ) = _
  ring

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude
end
