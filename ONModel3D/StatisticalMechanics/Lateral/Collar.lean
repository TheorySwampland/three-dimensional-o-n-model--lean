module

public import ONModel3D.StatisticalMechanics.Lateral.Probe
public import ONModel3D.StatisticalMechanics.Lateral.Levels
import ONModel3D.StatisticalMechanics.LayerChain.Interior
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Enlarging the observation box for the subarea estimate of
os/vector/surface.md, lines 73–96. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

theorem sparse_of_le {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {F : C(SpinConfiguration N, ℝ)} {V : Finset Site} {K : ℝ} {e : ℕ → ℝ}
    (he : Tendsto (fun L : ℕ => e L / (L : ℝ)^2) atTop (𝓝 0))
    (hb : ∀ L M : ℕ, (∀ x ∈ box L, move x V ⊆ box M) →
      (∑ x ∈ box L, response μ F x ^ 2) ≤ K * e M) : Sparse μ F := by
  have hd : Tendsto (fun L : ℕ => 2 * L + 1) atTop atTop :=
    tendsto_atTop_mono (fun L => by change L ≤ 2 * L + 1; omega) tendsto_id
  have ht := (he.comp hd).const_mul (9 * K)
  simp only [Function.comp_apply, mul_zero] at ht
  have hn (L : ℕ) : 0 ≤ ∑ x ∈ box L, response μ F x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun L => div_nonneg (hn L) (sq_nonneg _)) ?_
  filter_upwards [LayerChain.eventually_interior V, eventually_gt_atTop 0] with L hV hL
  have h := hb L (2 * L + 1) hV
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hm : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
    exact_mod_cast (show 2 * L + 1 ≤ 3 * L by omega)
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hp _) (by positivity)]
  exact (mul_le_mul h (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) (sq_nonneg _)
    ((hn L).trans h)).trans_eq (by ring)

theorem eventually_foot {k : Fin 3} {S : Finset Site} (hS : ∀ y ∈ S, y k = 0)
    (I : Finset Site) :
    ∀ᶠ n in atTop, ∀ a ∈ box n, ∀ x ∈ I,
      move (foot k (a + x)) S ⊆ LayerChain.face k (2 * n + 1) := by
  let V := I.biUnion fun x => move (foot k x) S
  filter_upwards [eventually_subset_box V] with n hn a ha x hx z hz
  obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hz
  change foot k (a + x) + y = z at he
  have hv : foot k x + y ∈ V := Finset.mem_biUnion.mpr ⟨x, hx, (mem_move _ _).mpr hy⟩
  have hk : (foot k x + y) k = 0 := by simp [foot, hS y hy]
  have h : z = a + (foot k x + y) - Pi.single k (a k) := by
    rw [← he]
    simp only [foot, Pi.add_apply, Pi.single_add]
    abel
  rw [h]
  exact Finset.mem_filter.mpr (LayerChain.axis_translate_mem ha (hn hv) hk)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
