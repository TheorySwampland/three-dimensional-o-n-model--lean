module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import Mathlib.Analysis.InnerProductSpace.Continuous
import ONModel3D.StatisticalMechanics.Cylinder

/-! Exterior approximations imply a trivial centered tail by the
finite-word mixing estimate. The outer observation limit and the
limit of growing holes are taken separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Reading Reference Erase Finset Filter
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (hp : ∀ S x, 0 < entries p S x)
    {S : Finset Site} {n D : ℕ} {C : ℝ} {u : Hilbert p}

def Tail (u : Hilbert p) : Prop :=
  ∀ D : ℕ, ∃ g : ∀ j, (↥(cubes.box j) → A) → ℝ,
    (∀ j, Reads (protectedSites (cubes.box j) (box D))ᶜ (g j)) ∧
      Tendsto (fun j => (Hilbert.tests p).expand (cubes.box j) (g j)) atTop (𝓝 u)

theorem Tail.bound (ht : Tail u) (hm : Mixing.Bound p C) (hD : n < D)
    (hs : S ⊆ box n) (f : (↥S → A) → ℝ) :
    |⟪(Hilbert.tests p).expand S f,u⟫ -
      (Hilbert.sample p hp).law ((Hilbert.tests p).expand S f) * (Hilbert.sample p hp).law u| ≤
        C * Real.sqrt ((n+1:ℝ)/D) * ‖(Hilbert.tests p).expand S f‖ * ‖u‖ := by
  obtain ⟨g,hg,hu⟩ := ht D
  have hL := (Hilbert.sample p hp).law.continuous.continuousAt.tendsto.comp hu
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.inner hu).sub
    (hL.const_mul _)).abs (hu.norm.const_mul _) ?_
  obtain ⟨k,hk⟩ := cubes.cover S
  filter_upwards [eventually_ge_atTop k] with j hj
  exact cross hp hm hD hs (hk.trans (cubes.increase hj)) f (g j) (hg j)

theorem Tail.orthogonal (ht : Tail u) (hm : Mixing.Bound p C)
    (hz : (Hilbert.sample p hp).law u = 0) (f : (↥S → A) → ℝ) :
    ⟪(Hilbert.tests p).expand S f,u⟫ = 0 := by
  obtain ⟨n,hn⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  have hv := (tendsto_const_nhds (x := (n+1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := ((hv.sqrt.const_mul C).mul_const ‖(Hilbert.tests p).expand S f‖).mul_const ‖u‖
  rw [Real.sqrt_zero,mul_zero,zero_mul,zero_mul] at hs
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine ge_of_tendsto hs ?_
  filter_upwards [eventually_gt_atTop n] with D hD
  simpa only [hz,mul_zero,sub_zero] using ht.bound hp hm hD hn f

theorem Tail.zero (ht : Tail u) (hm : Mixing.Bound p C)
    (hz : (Hilbert.sample p hp).law u = 0) : u = 0 := by
  obtain ⟨g,_,hu⟩ := ht 0
  have he : ⟪u,u⟫ = 0 := tendsto_nhds_unique
    (hu.inner tendsto_const_nhds)
    (tendsto_const_nhds.congr fun j => (ht.orthogonal hp hm hz (g j)).symm)
  exact inner_self_eq_zero.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
