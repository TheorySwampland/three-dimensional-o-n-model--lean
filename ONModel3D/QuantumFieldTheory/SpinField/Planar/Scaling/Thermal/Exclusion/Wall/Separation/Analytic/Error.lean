module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Detection

/-! Transport a local shell error through a separated product to
a completely arbitrary exterior angular test. The physical mirror
bound is used solely on the difference of the two representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter NonGaussian
open scoped Topology
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Shell (mirror)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open NonGaussian.Threshold (free_at_chi)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Y Z H : ι → Observable}
    {m : ℕ} {x : ι → Fin m → Site} {q : ι → Fin m → ℕ} {X : ι → Fin m → Observable}
    {M : ℝ}

def Small (l : Filter ι) (N : ι → ℕ) (E : ι → Observable) : Prop :=
  ∃ p C : ℝ, 0 ≤ p ∧ 0 < C ∧
    (∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ᶠ i in l,
      IsBoundedObservable (E i) ∧ DependsOn (E i) (box ⌊δ*N i⌋₊ : Set Site) ∧
      δ^p * prediction (E i) ⌊δ*N i⌋₊ ≤ C) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      Tendsto (fun i => mirror (freeState betaChi) (E i) ⌊δ*N i⌋₊) l (𝓝 0)

theorem Small.erase (ht : Current.BoundedTwist) (k : Fin m)
    (he : Small l (fun i => q i k) (fun i => Y i - Z i))
    (hn : Tendsto (fun i => q i k) l atTop) (hh : ∀ i, TestBound (H i) 1)
    (hs : ∀ᶠ i in l, Exterior (H i) (x i) (q i) ∧ ApartAt (x i) (q i) ∧
      (∀ j, 2 ≤ q i j) ∧ (∀ j, IsBoundedObservable (X i j)) ∧
      (∀ j, DependsOn (X i j) (box (q i j) : Set Site)) ∧
      (∀ j, j ≠ k → prediction (X i j) (q i j) ≤ M) ∧
      IsBoundedObservable (Y i) ∧ IsBoundedObservable (Z i)) :
    Tendsto (fun i => value (H i) (x i) (Function.update (X i) k (Y i)) -
      value (H i) (x i) (Function.update (X i) k (Z i))) l (𝓝 0) := by
  obtain ⟨p,C,hp,hc,hE,hm⟩ := he
  obtain ⟨D,hD,hb⟩ := exterior_bound free_at_chi ht
  have hu := ((detect ht hn hp hc hE hm).mul_const (M^(m-1))).const_mul (D^m)
  rw [zero_mul,mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hs,hE (1/4) (by norm_num) (by norm_num)] with i hi hg
  obtain ⟨hd,ha,hq,hx,hl,hj,hy,hz⟩ := hi
  rw [Real.norm_eq_abs,value_sub hx k hy hz ⟨(hh i).1,1,(hh i).2⟩]
  refine value_update hb hD (hh i) hd ha hq hx hl k hj hg.1 (hg.2.1.mono ?_) le_rfl
  refine Finset.coe_subset.mpr (Critical.Cut.box_subset ?_)
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
