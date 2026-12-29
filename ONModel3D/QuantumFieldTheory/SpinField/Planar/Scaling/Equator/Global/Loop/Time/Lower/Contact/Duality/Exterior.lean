module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Low
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Truncate

/-! Operators commuting with a finite site window have uniformly bounded exterior approximants. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Light.Edge (Fixed digit digit_extend norm_onRegion budget budget_nonneg tendsto_budget avoid)
open Light.Plane (Whole atom)
open Equator.Plane (Bit block layer mem_block)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config}

private def cylinderTest (ν : ProbabilityMeasure Config) (d : ℕ) : Finset (Whole ν) := by
  classical
  exact (block d (layer d)).powerset.biUnion fun a =>
    (Finset.univ : Finset (Row a)).image (atom ν)

private theorem cylinderTest_mem {d : ℕ} {a : Finset Bit} (ha : a ⊆ block d (layer d)) (x : Row a) :
    atom ν x ∈ cylinderTest ν d := by
  classical
  unfold cylinderTest
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_powerset.mpr ha, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

private theorem digit_fixed (hν : IsFreeBoundaryState betaChi ν) {u : Finset Bit}
    (M : Matrix (Row u) (Row u) ℂ) {K : ℝ} (hK : ‖M‖ ≤ K) :
    Fixed hν (u.image Prod.fst) K (digit hν u M) := by
  obtain ⟨k, hk⟩ := (avoid u).exists
  have hu : u ⊆ block k (u.image Prod.fst) :=
    fun i hi => mem_block.mpr ⟨Finset.mem_image_of_mem Prod.fst hi, hk i hi⟩
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row (block k (u.image Prod.fst)))
  refine ⟨k, e.symm (Light.Wave.onRegion hu M), ?_, digit_extend hν hu M⟩
  have hn : ‖e.symm (Light.Wave.onRegion hu M)‖ = ‖M‖ :=
    (StarAlgEquiv.norm_map e.symm _).trans (norm_onRegion hu M)
  exact hn.le.trans hK

theorem exterior (hν : IsFreeBoundaryState betaChi ν) (Y : Whole ν →L[ℂ] Whole ν) (K : ℝ)
    (happrox : ∀ x : Finset (Whole ν), ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
        ‖M‖ ≤ K ∧ ∀ z ∈ x, ‖digit hν s M z - Y z‖ ≤ ε)
    (B : Finset Sweep.Site)
    (hcomm : ∀ (s : Finset Bit), (∀ j ∈ s, j.1 ∈ B) →
      ∀ M : Matrix (Row s) (Row s) ℂ, Commute (digit hν s M) Y) :
    ∃ T : ℕ → Whole ν →L[ℂ] Whole ν,
      (∀ d, ∃ E : Finset Sweep.Site, Disjoint E B ∧ Fixed hν E K (T d)) ∧
      ∀ x y : Whole ν, Tendsto (fun d => inner ℂ x (T d y)) atTop (𝓝 (inner ℂ x (Y y))) := by
  have hrow (d : ℕ) : ∃ T : Whole ν →L[ℂ] Whole ν,
      (∃ E : Finset Sweep.Site, Disjoint E B ∧ Fixed hν E K T) ∧
      ∀ {a b : Finset Bit} (x : Row a) (y : Row b),
        a ⊆ block d (layer d) → b ⊆ block d (layer d) →
        ‖inner ℂ (atom ν x) (T (atom ν y)) - inner ℂ (atom ν x) (Y (atom ν y))‖ ≤
          4*K*budget B d + ‖atom ν x‖ * (1/((d : ℝ)+1)) := by
    have hd : 0 < (1 : ℝ)/((d : ℝ)+1) := by positivity
    obtain ⟨s, M, hs, hM, hm⟩ := low hν Y K happrox (block d B)
      (fun t ht => hcomm t (fun j hj => (mem_block.mp (ht hj)).1)) (cylinderTest ν d) hd
    obtain ⟨u, N, hu, hN, hhigh⟩ := high hν hs M
    have hE : Disjoint (u.image Prod.fst) B := by
      apply Finset.disjoint_left.mpr
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hu i hi
    refine ⟨digit hν u N, ⟨u.image Prod.fst, hE, digit_fixed hν N (hN.trans hM)⟩, ?_⟩
    intro a b x y ha hb
    have hxy := hhigh x y (fun i hi => (mem_block.mp (ha hi)).2) (fun i hi => (mem_block.mp (hb hi)).2)
    rw [norm_sub_rev] at hxy
    have h₁ := hxy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (by norm_num)) (budget_nonneg B d))
    have h₂ : ‖inner ℂ (atom ν x) (digit hν s M (atom ν y)) - inner ℂ (atom ν x) (Y (atom ν y))‖ ≤
        ‖atom ν x‖*(1/((d : ℝ)+1)) := by
      rw [← inner_sub_right (𝕜 := ℂ) (atom ν x) (digit hν s M (atom ν y)) (Y (atom ν y))]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hm (atom ν y) (cylinderTest_mem hb y)) (norm_nonneg _))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  choose T hT herror using hrow
  refine ⟨T, hT, Light.Edge.Coarse.weak_of_atoms ν Y T (K := K) ?_ ?_⟩
  · intro d
    obtain ⟨E, _, hE⟩ := hT d
    exact hE.bound
  · intro a x b y
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h₁ := (tendsto_budget B).const_mul (4*K)
    have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖atom ν x‖
    have hlim := h₁.add h₂
    simp only [mul_zero, zero_add] at hlim
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    have hd : Tendsto (fun d => block d (layer d)) atTop atTop := by
      simpa only [Finset.union_empty] using Equator.Plane.Limit.exhaust ∅
    filter_upwards [hd.eventually_ge_atTop a, hd.eventually_ge_atTop b] with d ha hb
    exact herror d x y ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
