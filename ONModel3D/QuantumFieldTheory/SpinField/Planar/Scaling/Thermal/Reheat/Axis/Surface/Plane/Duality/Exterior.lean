module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Exterior

/-! Commuting with all digit readings on a region gives weak
approximation by readings supported entirely on its complement. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Equator.Plane (block layer mem_block)
open scoped Matrix.Norms.L2Operator

variable (β : Band)

open Surface.Plane.Edge (Fixed digit digit_extend)
open Light.Edge (norm_onRegion budget budget_nonneg tendsto_budget avoid)
open Light.Plane (atom)
open Lower.Duality (cylinderTest cylinderTest_mem)

private theorem digit_fixed {u : Finset Bit}
    (M : Matrix (Row u) (Row u) ℂ) {K : ℝ} (hK : ‖M‖ ≤ K) :
    Fixed β (u.image Prod.fst) K (digit β u M) := by
  obtain ⟨k, hk⟩ := (avoid u).exists
  have hu : u ⊆ block k (u.image Prod.fst) :=
    fun i hi => mem_block.mpr ⟨Finset.mem_image_of_mem Prod.fst hi, hk i hi⟩
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row (block k (u.image Prod.fst)))
  refine ⟨k, e.symm (Light.Wave.onRegion hu M), ?_, digit_extend β hu M⟩
  have hn : ‖e.symm (Light.Wave.onRegion hu M)‖ = ‖M‖ :=
    (StarAlgEquiv.norm_map e.symm _).trans (norm_onRegion hu M)
  exact hn.le.trans hK

theorem exterior (Y : Whole β →L[ℂ] Whole β) (K : ℝ)
    (happrox : ∀ x : Finset (Whole β), ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
        ‖M‖ ≤ K ∧ ∀ z ∈ x, ‖digit β s M z - Y z‖ ≤ ε)
    (B : Finset Sweep.Site)
    (hcomm : ∀ (s : Finset Bit), (∀ j ∈ s, j.1 ∈ B) →
      ∀ M : Matrix (Row s) (Row s) ℂ, Commute (digit β s M) Y) :
    ∃ T : ℕ → Whole β →L[ℂ] Whole β,
      (∀ d, ∃ E : Finset Sweep.Site, Disjoint E B ∧ Fixed β E K (T d)) ∧
      ∀ x y : Whole β, Tendsto (fun d => inner ℂ x (T d y)) atTop (𝓝 (inner ℂ x (Y y))) := by
  have hrow (d : ℕ) : ∃ T : Whole β →L[ℂ] Whole β,
      (∃ E : Finset Sweep.Site, Disjoint E B ∧ Fixed β E K T) ∧
      ∀ {a b : Finset Bit} (x : Row a) (y : Row b),
        a ⊆ block d (layer d) → b ⊆ block d (layer d) →
        ‖inner ℂ (atom (XY.freeState β) x) (T (atom (XY.freeState β) y)) - inner ℂ (atom (XY.freeState β) x) (Y (atom (XY.freeState β) y))‖ ≤
          4*K*budget B d + ‖atom (XY.freeState β) x‖ * (1/((d : ℝ)+1)) := by
    have hd : 0 < (1 : ℝ)/((d : ℝ)+1) := by positivity
    obtain ⟨s, M, hs, hM, hm⟩ := low β Y K happrox (block d B)
      (fun t ht => hcomm t (fun j hj => (mem_block.mp (ht hj)).1)) (cylinderTest (XY.freeState β) d) hd
    obtain ⟨u, N, hu, hN, hhigh⟩ := high β hs M
    have hE : Disjoint (u.image Prod.fst) B := by
      apply Finset.disjoint_left.mpr
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hu i hi
    refine ⟨digit β u N, ⟨u.image Prod.fst, hE, digit_fixed β N (hN.trans hM)⟩, ?_⟩
    intro a b x y ha hb
    have hxy := hhigh x y (fun i hi => (mem_block.mp (ha hi)).2) (fun i hi => (mem_block.mp (hb hi)).2)
    rw [norm_sub_rev] at hxy
    have h₁ := hxy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (by norm_num)) (budget_nonneg B d))
    have h₂ : ‖inner ℂ (atom (XY.freeState β) x) (digit β s M (atom (XY.freeState β) y)) - inner ℂ (atom (XY.freeState β) x) (Y (atom (XY.freeState β) y))‖ ≤
        ‖atom (XY.freeState β) x‖*(1/((d : ℝ)+1)) := by
      rw [← inner_sub_right (𝕜 := ℂ) (atom (XY.freeState β) x) (digit β s M (atom (XY.freeState β) y)) (Y (atom (XY.freeState β) y))]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hm (atom (XY.freeState β) y) (cylinderTest_mem hb y)) (norm_nonneg _))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  choose T hT herror using hrow
  refine ⟨T, hT, Light.Edge.Coarse.weak_of_atoms (XY.freeState β) Y T (K := K) ?_ ?_⟩
  · intro d
    obtain ⟨E, _, hE⟩ := hT d
    exact hE.bound
  · intro a x b y
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h₁ := (tendsto_budget B).const_mul (4*K)
    have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖atom (XY.freeState β) x‖
    have hlim := h₁.add h₂
    simp only [mul_zero, zero_add] at hlim
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    have hd : Tendsto (fun d => block d (layer d)) atTop atTop := by
      simpa only [Finset.union_empty] using Equator.Plane.Limit.exhaust ∅
    filter_upwards [hd.eventually_ge_atTop a, hd.eventually_ge_atTop b] with d ha hb
    exact herror d x y ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
