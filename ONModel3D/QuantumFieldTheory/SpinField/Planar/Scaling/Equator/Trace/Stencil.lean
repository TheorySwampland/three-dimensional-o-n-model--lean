module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Mirror
public import MaximalCorrelation.Axis

/-! A local centered shear observable gives a finite scalar spin
reading by integrating its divergence in a spatial direction. The
time support grows by at most one lattice layer, independently of
the truncation length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical Collision Difference
open QFTInfra.LatticeMaximalCorrelation (Normal)
open StatisticalMechanics (shift continuous_shift)

structure Stencil extends Sensor where
  region : Finset Site
  base : ℤ
  above : ∀ x ∈ region, base ≤ x 0
  depends : ∀ i j, DependsOn (value i j) (region : Set Site)

namespace Stencil

variable (T : Stencil)

def footprint (R : ℕ) : Finset Site :=
  (Finset.range R).biUnion fun r => Finset.univ.biUnion fun i =>
    T.region.image (fun x => middle 1 r 0 + step i + x) ∪
    T.region.image (fun x => middle 1 r 0 - step i + x)

theorem above_footprint (R : ℕ) :
    (T.footprint R : Set Site) ⊆ {x | 2 * (T.base - 1) ≤ (Normal.axis 0).ht x} := by
  intro x hx
  change 2 * (T.base - 1) ≤ (Normal.axis 0).ht x
  rw [Normal.axis_ht]
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr
  have hz : middle 1 r 0 0 = 0 := by simp [middle, endPoint, step]
  have he : step i 0 = 1 ∨ step i 0 = 0 := by
    by_cases h : 0 = i <;> simp [step, h]
  rcases Finset.mem_union.mp hi with ha | ha
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have := T.above y hy
    simp only [Pi.add_apply]
    omega
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have := T.above y hy
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

variable (ν : State)

def tensor (σ : SpinConfiguration 2) : Tensor := fun i j x => T.localValue ν x σ i j

def scalar (R : ℕ) (σ : SpinConfiguration 2) : ℝ :=
  -3 * primitive (flux (T.tensor ν σ)) 1 R 0

theorem scalar_eq (R : ℕ) (σ : SpinConfiguration 2) :
    T.scalar ν R σ = trace (corrected (T.tensor ν σ) 1 R) 0 :=
  (trace_corrected (T.tensor ν σ) 1 R 0 (T.traceless_local ν 0 σ)).symm

theorem continuous_scalar (R : ℕ) : Continuous (T.scalar ν R) := by
  have hc (x : Site) (i j : Fin 3) :
      Continuous (fun σ => T.localValue ν x σ i j) :=
    ((T.value i j).continuous.comp (continuous_shift x)).sub continuous_const
  unfold scalar primitive flux divergence delta tensor
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (hc _ _ _).sub (hc _ _ _)).neg

theorem depends_scalar (R : ℕ) :
    DependsOn (T.scalar ν R) (T.footprint R : Set Site) := by
  intro σ τ h
  refine congrArg ((-3 : ℝ) * ·) (congrArg Neg.neg (Finset.sum_congr rfl fun r hr => ?_))
  unfold flux divergence
  refine Finset.sum_congr rfl fun i hi => ?_
  have he (z : Site) (hz : ∀ x ∈ T.region, z + x ∈ T.footprint R) :
      T.localValue ν z σ i 1 = T.localValue ν z τ i 1 := by
    exact congrArg (· - _) (T.depends i 1 (x := shift z σ) (y := shift z τ)
      (fun x hx => h _ (hz x hx)))
  unfold delta tensor
  refine congrArg₂ (· - ·) (he _ fun x hx => ?_) (he _ fun x hx => ?_)
  · exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩⟩

def mirror (R : ℕ) : Mirror ν where
  axis := Normal.axis 0
  level := 2 * (T.base - 1)
  trace := {
    value := T.scalar ν R
    support := T.footprint R
    finite := (T.footprint R).finite_toSet
    above := T.above_footprint R
    regular := ⟨(T.continuous_scalar ν R).measurable,
      (T.continuous_scalar ν R).memLp_of_hasCompactSupport (.of_compactSpace _),
      T.depends_scalar ν R⟩
  }

end Stencil
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
