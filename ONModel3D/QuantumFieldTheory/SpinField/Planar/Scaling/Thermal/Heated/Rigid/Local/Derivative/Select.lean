module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Conclusion

/-! Select a radius and a center on its axis. A uniformly bounded gain leaves the original witness usable. An unbounded gain forces the maximizing radius to be small compared with the full row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

namespace Derivative

structure Selected (f : ℕ → ℤ → ℝ) (r A : ℕ) (c D : ℝ) (j : ℕ) (u : ℤ) : Prop where
  first : r ≤ j
  last : j ≤ A
  offset : |u| ≤ (j:ℤ)
  lower : c ≤ f j u
  upper : ∀ k : ℕ, r ≤ k → k ≤ A → ∀ v : ℤ, |v| ≤ (k:ℤ) → f k v ≤ D * f j u

private theorem maximize (f : ℕ → ℤ → ℝ) (hr : r ≤ n) (hf : C ≤ f r r) :
    ∃ j u, Selected f r n C 1 j u := by
  let S := (Finset.Icc r n ×ˢ Finset.Icc (-(n:ℤ)) (n:ℤ)).filter
    (fun p => |p.2| ≤ (p.1:ℤ))
  have hS (k : ℕ) (v : ℤ) : (k,v) ∈ S ↔ r ≤ k ∧ k ≤ n ∧ |v| ≤ (k:ℤ) := by
    simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,abs_le]
    omega
  have hh := (hS r r).mpr ⟨le_rfl,hr,by simp⟩
  obtain ⟨⟨j,u⟩,hju,hm⟩ := Finset.exists_max_image S (fun p => f p.1 p.2) ⟨_,hh⟩
  obtain ⟨hj,hj',hu⟩ := (hS j u).mp hju
  refine ⟨j,u,hj,hj',hu,hf.trans (hm _ hh),fun k hk hk' v hv => ?_⟩
  rw [one_mul]
  exact hm _ ((hS k v).mpr ⟨hk,hk',hv⟩)

theorem select {f : ℕ → ℕ → ℤ → ℝ} {r A n : ℕ → ℕ}
    (hn : ∀ i, 0 < n i) (hc : 0 < C) (hr : ∀ i, r i ≤ A i)
    (hf : ∀ i, C ≤ f i (r i) (r i))
    (hs : Tendsto (fun i => (r i:ℝ)/n i) atTop (𝓝 0))
    (hb : ∀ δ > (0:ℝ), ∃ B : ℝ, ∀ i j, r i ≤ j → j ≤ A i →
      δ*n i ≤ (j:ℝ) → ∀ u : ℤ, |u| ≤ (j:ℤ) → f i j u ≤ B) :
    ∃ (v j : ℕ → ℕ) (u : ℕ → ℤ) (D : ℝ), 0 < D ∧ Tendsto v atTop atTop ∧
      Tendsto (fun i => (j i:ℝ)/n (v i)) atTop (𝓝 0) ∧
      ∀ i, Selected (f (v i)) (r (v i)) (A (v i)) C D (j i) (u i) := by
  choose j u h using fun i => maximize (f i) (hr i) (hf i)
  by_cases he : ∃ B : ℝ, ∀ᶠ i in atTop, f i (j i) (u i) ≤ B
  · obtain ⟨B,hB⟩ := he
    obtain ⟨N,hN⟩ := eventually_atTop.mp hB
    let v (i : ℕ) := i+N
    have hv : Tendsto v atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
    have hpos := hc.trans_le ((h N).lower.trans (hN N le_rfl))
    refine ⟨v,r ∘ v,fun i => (r (v i):ℤ),B/C,by positivity,hv,hs.comp hv,fun i => ?_⟩
    refine ⟨le_rfl,hr _,by simp,hf _,fun k hk hk' w hw => ?_⟩
    have hh := (h (v i)).upper k hk hk' w hw
    rw [one_mul] at hh
    refine (hh.trans (hN _ (Nat.le_add_left ..))).trans ?_
    exact (div_mul_cancel₀ _ hc.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hf _) (div_pos hpos hc).le)
  · push Not at he
    have hu (i : ℕ) : ∃ k, i ≤ k ∧ (i:ℝ) < f k (j k) (u k) := frequently_atTop.mp (he i) i
    choose v hv hlarge using hu
    refine ⟨v,j ∘ v,u ∘ v,1,zero_lt_one,tendsto_atTop_mono hv tendsto_id,?_,fun i => h (v i)⟩
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨B,hB⟩ := hb δ hδ
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B] with i hi
    have hh := h (v i)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (Nat.cast_pos.mpr (hn _))]
    exact lt_of_not_ge fun hg => (hi.trans_lt (hlarge i)).not_ge
      (hB _ _ hh.first hh.last hg _ hh.offset)

end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
