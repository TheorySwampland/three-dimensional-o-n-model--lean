module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Series.Bound
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exchange the spatial sum with the expanding observation limit.
Finite sums of slice prices are continuous in the common Hilbert space,
which passes every absolute moment bound to the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

open Restart.Layer
open Reading.Orbit renaming weight → stageWeight

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}

open Recovery.Layer.Band.Tree (combine)

variable {u : ℕ → Site → regular hk} {g : Site → regular hk}

private theorem rows_small (hz : ∀ n x, x ∉ box (combine n r) → u n x = 0)
    (hc : ∀ x : ℕ → Site, Small (fun n => u (n+1) (x n) - u n (x n))) :
    Small (fun n => (∑ x ∈ box (combine (n+1) r), u (n+1) x) -
      ∑ x ∈ box (combine n r), u n x) := by
  intro p hp d
  refine Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) (moment_nonneg ..)) ?_
    (all_increments hz hc d hp).prod
  intro n
  have hl : box (combine n r) ⊆ box (combine (n+1) r) :=
    Critical.Cut.box_subset ((fine_mono r).monotone (Nat.le_succ n))
  have he := sum_subset hl (fun x _ hx => hz n x hx)
  have hz' (x : Site) (hx : x ∉ box (combine (n+1) r)) :
      stageWeight d n * moment p (increment u n x) = 0 := by
    rw [increment_zero hz _ x hx,moment_zero,mul_zero]
  dsimp only
  rw [he,← sum_sub_distrib,tsum_eq_sum hz',← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (weight_one ..))
  unfold moment
  rw [Submodule.coe_sum]
  exact finite_lp (box (combine (n+1) r)) (fun x => (increment u n x).val) (by omega : 1 ≤ p)
    fun x _ => regular_moment (increment u n x) p

private theorem costs (hs : ∀ n x, Supported (cubes.box n) (u n x))
    (hz : ∀ n x, x ∉ box (combine n r) → u n x = 0)
    (hc : ∀ x : ℕ → Site, Small (fun n => u (n+1) (x n) - u n (x n)))
    (ht : ∀ x, Tendsto (fun n => (u n x).val) atTop (𝓝 (g x).val))
    (m p : ℕ) (hp : 2 ≤ p) : Summable fun x => Moment.size hk m p (g x).val := by
  have h₀ : Moment.size hk m p (0 : regular hk).val = 0 := by
    change ∑' j, Moment.price hk m p 0 j = 0
    refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) (fun j => ?_)).trans tsum_zero
    rw [Moment.price,map_zero,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),
      toReal_eLpNorm,lpNorm_zero,mul_zero]
  obtain ⟨D,hD,h⟩ := majorant (by positivity : (0:ℝ) ≤ 4 * 2^m)
    (fun f : regular hk => Moment.size hk m p f.val) h₀ (size_add m hp)
    (fun _ _ h => local_size hp h) hs hz (all_increments hz hc (m+1) hp)
  refine Summable.of_nonneg_of_le (fun _ => Moment.size_nonneg ..) (fun x => ?_) hD
  refine le_of_tendsto ((Moment.total hk m p hp (g x)).tendsto_sum_nat)
    (.of_forall fun N => ?_)
  have ht' := tendsto_finsetSum (range N) fun j _ =>
    ((Moment.continuous_price hk j m p (by omega)).tendsto _).comp (ht x)
  exact le_of_tendsto ht' (.of_forall fun n =>
    ((Moment.total hk m p hp (u n x)).summable.sum_le_tsum (range N)
      (fun j _ => Moment.price_nonneg ..)).trans (h n x))

theorem series (u : ℕ → Site → regular hk) (g : Site → regular hk)
    (hs : ∀ n x, Supported (cubes.box n) (u n x))
    (hz : ∀ n x, x ∉ box (combine n r) → u n x = 0)
    (hc : ∀ x : ℕ → Site, Small (fun n => u (n+1) (x n) - u n (x n)))
    (ht : ∀ x, Tendsto (fun n => (u n x).val) atTop (𝓝 (g x).val)) :
    (∀ m p, 2 ≤ p → Summable (fun x => Moment.size hk m p (g x).val)) ∧
      ∃ G : regular hk, HasSum (fun x => (g x).val) G.val ∧
        Close (fun n => ∑ x ∈ box (combine n r), u n x) (fun _ => G) := by
  refine ⟨costs hs hz hc ht,?_⟩
  obtain ⟨G,hG,hClose⟩ := limit (fun n => ∑ x ∈ box (combine n r), u n x)
    (fun n => Supported.sum _ _ (fun x _ => hs n x)) (rows_small hz hc)
  obtain ⟨D,hD,h⟩ := majorant (d := 0) (p := 2) zero_le_one (fun f : regular hk => ‖f.val‖)
    (by simp) (fun f g => norm_add_le f.val g.val)
    (fun n f _ => by
      simpa only [moment,stageWeight,pow_zero,one_mul] using!
        Moment.two_le (p := 2) le_rfl (regular_moment f 2)) hs hz (all_increments hz hc 0 le_rfl)
  have hh (x : Site) : ‖(g x).val‖ ≤ D x :=
    le_of_tendsto (ht x).norm (.of_forall fun n => h n x)
  have gl : Summable fun x => (g x).val := hD.of_norm_bounded hh
  have he := tendsto_tsum_of_dominated_convergence (f := fun n x => (u n x).val) hD ht (.of_forall h)
  have hL : Tendsto (fun n => ∑' x, (u n x).val) atTop (𝓝 G.val) := by
    refine hG.congr' (.of_forall fun n => ?_)
    rw [Submodule.coe_sum]
    exact (tsum_eq_sum (s := box (combine n r)) (fun x hx => by rw [hz n x hx]; rfl)).symm
  exact ⟨G,(tendsto_nhds_unique he hL) ▸ gl.hasSum,hClose⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
