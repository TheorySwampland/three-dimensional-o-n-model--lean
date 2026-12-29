module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Excise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform finite letter floor lets single-site exterior
invariance pass to joint exterior approximation for any finite hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Reference Meet.Reading Meet.Reading.Orbit LocalTest MeasureTheory Finset Filter Submodule
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {κ : ℝ} {i : Site}

private theorem cut_square (hp : ∀ B x, 0 < entries q B x) (S : Finset Site)
    (x : ↥({i} : Finset Site) → A) (a : (↥S → A) → ℝ) :
    ‖cut {i} x ((Hilbert.tests q).expand S a)‖ ^ 2 =
      ∑ y, q.toMeasure.real (event {i} x ∩ event S y) * a y ^ 2 := by
  let Q := Hilbert.sample q hp
  let f := (Hilbert.tests q).expand S a
  change ‖cut {i} x f‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, cut_inner, nested (Subset.refl _),
    ite_eq_left (show project (Subset.refl ({i} : Finset Site)) x = x from rfl)]
  have ht := Q.test_inner S a (cut {i} x f)
  change ⟪f,cut {i} x f⟫ = _ at ht
  refine ht.trans (sum_congr rfl fun y _ => ?_)
  have hw (g : Hilbert q) : entries q S y * Q.average S y g = ⟪(Hilbert.tests q).word S y,g⟫ :=
    Q.weighted_average S y g
  have he : cut S y f = a y • (Hilbert.tests q).word S y := restrict_expand S y a
  rw [hw, ← cut_one S y, cut_inner, cut_commute, he]
  change a y * ⟪(Hilbert.tests q).one, (LocalTest.restrict q {i} x)
    (a y • (Hilbert.tests q).word S y)⟫ = _
  rw [map_smul, real_inner_smul_right]
  change a y * (a y * ⟪(Hilbert.tests q).one, cut {i} x ((Hilbert.tests q).word S y)⟫) = _
  rw [← cut_inner, cut_one]
  have ha : ⟪(Hilbert.tests q).word {i} x,(Hilbert.tests q).word S y⟫ =
      q.toMeasure.real (event {i} x ∩ event S y) :=
    overlap _ (measurable_event {i} x) (measurable_event S y)
  rw [ha]
  ring

private theorem cut_floor (hκ : 0 < κ) (hq : Lower q κ) {S : Finset Site} (hi : i ∉ S)
    (x : ↥({i} : Finset Site) → A) (a : (↥S → A) → ℝ) :
    κ * ‖(Hilbert.tests q).expand S a‖ ^ 2 ≤ ‖cut {i} x ((Hilbert.tests q).expand S a)‖ ^ 2 := by
  have he : ‖(Hilbert.tests q).expand S a‖ ^ 2 =
      ∑ y, entries q S y * a y ^ 2 := (Hilbert.sample q (positive hq hκ)).norm_expand S a
  rw [he, mul_sum, cut_square (positive hq hκ)]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Meet.Restart.Layer.floor_event hκ.le hq hi x y) (sq_nonneg _)

private theorem fixed_floor (hκ : 0 < κ) (hq : Lower q κ) (x : ↥({i} : Finset Site) → A)
    {f : Hilbert q} (hf : condition q i f = f) :
    κ * ‖f‖ ^ 2 ≤ ‖cut {i} x f‖ ^ 2 := by
  have ht := starProjection_tendsto_closure_iSup (fun n => window q (puncture i n))
    (fun _ _ hm => window_mono (puncture_mono i hm)) f
  simp only [window_localize (positive hq hκ), puncture_sup] at ht
  change Tendsto (fun n => (Hilbert.sample q (positive hq hκ)).localize (puncture i n) f)
    atTop (𝓝 (condition q i f)) at ht
  rw [hf] at ht
  have hm := ((LocalTest.restrict q {i} x).continuous.tendsto _).comp ht
  refine le_of_tendsto_of_tendsto' ((ht.norm.pow 2).const_mul κ) (hm.norm.pow 2) fun n => ?_
  simp only [Function.comp_apply, Sample.localize_apply, Sample.projection]
  exact cut_floor hκ hq (notMem_erase i (cubes.box n)) x _

private theorem erase_bound (hκ : 0 < κ) (hq : Lower q κ)
    {f : Hilbert q} (hf : condition q i f = f) (S : Finset Site) :
    Real.sqrt κ * ‖f - (Hilbert.sample q (positive hq hκ)).localize (S.erase i) f‖ ≤
      ‖f - (Hilbert.sample q (positive hq hκ)).localize S f‖ := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure q.toMeasure
  let Q := Hilbert.sample q (positive hq hκ)
  let x : ↥({i} : Finset Site) → A := fun _ => ω i
  let a := fun y => Q.average S y f
  obtain ⟨g, hg⟩ := Meet.Restart.Layer.freeze q S x a
  let G := (Hilbert.tests q).expand (S.erase i) g
  have hb : ‖f - Q.localize (S.erase i) f‖ ≤ ‖f - G‖ := by
    rw [Sample.localize_apply]
    exact Q.best _ g f
  have hm : condition q i (f - G) = f - G := by
    rw [map_sub, hf, show condition q i G = G from condition_expand (notMem_erase _ _) g]
  refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans ?_
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hκ.le]
  refine (fixed_floor hκ hq x hm).trans ?_
  have he : cut {i} x (f - G) = cut {i} x (f - Q.localize S f) := by
    change LocalTest.restrict q {i} x (f - G) = LocalTest.restrict q {i} x (f - Q.localize S f)
    rw [map_sub, map_sub, Sample.localize_apply]
    exact congrArg (_ - ·) hg
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (cut_le _ _ _) _

theorem excise_bound (hκ : 0 < κ) (hq : Lower q κ) (W : Finset Site) (f : Hilbert q)
    (hf : ∀ j ∈ W, condition q j f = f) (S : Finset Site) :
    Real.sqrt κ ^ W.card * ‖f - (Hilbert.sample q (positive hq hκ)).localize (S \ W) f‖ ≤
      ‖f - (Hilbert.sample q (positive hq hκ)).localize S f‖ := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert j W hj ih =>
    rw [card_insert_of_notMem hj, pow_succ, mul_assoc, sdiff_insert]
    exact (mul_le_mul_of_nonneg_left (erase_bound hκ hq (hf j (mem_insert_self ..)) (S \ W))
      (by positivity)).trans (ih fun v hv => hf v (mem_insert_of_mem hv))

theorem excise (hκ : 0 < κ) (hq : Lower q κ) (W : Finset Site) (f : Hilbert q)
    (hf : ∀ i ∈ W, condition q i f = f) :
    ∃ g : ∀ n, (↥(box n \ W) → A) → ℝ,
      Tendsto (fun n => (Hilbert.tests q).expand (box n \ W) (g n)) atTop (𝓝 f) := by
  let Q := Hilbert.sample q (positive hq hκ)
  have ht := full_localize (positive hq hκ) f
  have hs := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul ((Real.sqrt κ) ^ W.card)⁻¹
  rw [mul_zero] at hs
  have hl : Tendsto (fun n => Q.localize (box n \ W) f) atTop (𝓝 f) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs)
    rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, le_inv_mul_iff₀ (by positivity)]
    exact excise_bound hκ hq W f hf (box n)
  refine ⟨fun n x => Q.average (box n \ W) x f, ?_⟩
  simpa only [Sample.localize_apply, Sample.projection] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
