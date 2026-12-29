module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Clear

/-! At each fixed positive margin the same bound works for every
translated configuration and every member of a finite family of
local tables. The number of sites visible to the angular test does
not enter this bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter NonGaussian
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {r : ℝ} {m : ℕ}
    {X : ι → Fin m → Stress.Fixed.Observable} {W : ι → Stress.Fixed.Observable}

theorem costs (h : ∀ k, Priced l N (fun i => X i k)) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ M > (0:ℝ), ∀ᶠ i in l, ∀ k, IsBoundedObservable (X i k) ∧
      DependsOn (X i k) (QFTModel.ONModel3D.box ⌊r*N i⌋₊ : Set Site) ∧ prediction (X i k) ⌊r*N i⌋₊ ≤ M := by
  choose p C hC hc using h
  obtain ⟨D,hD⟩ := (Set.finite_range (fun k => C k / r^(p k))).bddAbove
  refine ⟨max D 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  filter_upwards [eventually_all.mpr fun k => hc k r hr hu] with i hi k
  exact ⟨(hi k).1,(hi k).2.1,((le_div_iff₀' (pow_pos hr (p k))).mpr (hi k).2.2).trans
    ((hD (Set.mem_range_self k)).trans (le_max_left ..))⟩

theorem uniform (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (h : ∀ k, Priced l N (fun i => X i k))
    (hr : 0 < r) (hu : r ≤ 1) :
    ∃ B > (0:ℝ), ∀ᶠ i in l, ∀ x z, Clear (N i) r (W i) x →
      (∀ k, dist (z k) (x k) ≤ r*N i) → |value (W i) z (X i)| ≤ B := by
  obtain ⟨M,hM,hm⟩ := costs h hr hu
  obtain ⟨C,hC,hb⟩ := exterior_bound free_at_chi ht
  have hg : Tendsto (fun i => ⌊r*N i⌋₊) l atTop := (tendsto_nat_floor_mul_atTop _ hr).comp hn
  refine ⟨C^m * M^m,by positivity,?_⟩
  filter_upwards [hm,hg.eventually_ge_atTop 2,hn.eventually (eventually_gt_atTop 0)]
    with i hi hi' hi'' x z hx hz
  obtain ⟨ha,hd⟩ := hx.move hr hi'' hz
  refine (hb (X := X i) (fun _ => hi') ha (fun k => (hi k).1) (fun k => (hi k).2.1)
    (hw i) hd).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _))
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun k _ => prediction_nonneg (X i k) ⌊r*N i⌋₊) (fun k _ => (hi k).2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
