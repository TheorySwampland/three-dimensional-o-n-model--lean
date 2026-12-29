module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Unweight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.SiteLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra

/-! The true punctured letter probabilities converge in each finite moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory Meet.Reading.Orbit.Insertion

variable {u : ℕ → regular hk} {f : regular hk}

theorem Strong.congr (h : Strong hk u f) {v : ℕ → regular hk}
    (he : u =ᶠ[atTop] v) : Strong hk v f :=
  fun p hp => (h p hp).congr' (he.mono fun _ hn => by rw [hn])

theorem Strong.mark (e : Estimates hk) (S : Finset Site) (x : ↥S → A)
    (h : Strong hk u f) : Strong hk (fun n => flag S x (u n)) (flag S x f) := by
  have he (v : regular hk) : times v ⟨_,regular_word e S x⟩ = flag S x v := by
    have hu : (⟨_,regular_word e S x⟩ : regular hk) = flag S x ⟨_,regular_one e⟩ :=
      Subtype.ext (cut_one S x).symm
    rw [hu,multiply_cut,times_unit e]
  simpa only [he] using h.product (Strong.fixed ⟨_,regular_word e S x⟩)

theorem Strong.punctured (e : Estimates hk) (i : Site) (f : regular hk) :
    Strong hk (fun n => restrictTest e (puncture i n) f) (eliminate e i f) := by
  intro p hp
  let g := eliminate e i f
  let u := fun n => restrictTest e (puncture i n) f
  let D := moment (2*p) f + moment (2*p) g
  have hm (n : ℕ) : moment (2*p) (u n - g) ≤ D := by
    have hu : moment (2*p) (u n) ≤ moment (2*p) f :=
      local_lp hk (puncture i n) (2*p) (by omega) (regular_moment f _)
    have hs := lpNorm_sub_le (regular_moment (u n) (2*p))
      (g := ⇑g.val) (by exact_mod_cast (show 1 ≤ 2*p by omega))
    rw [← toReal_eLpNorm,← eLpNorm_congr_ae (Lp.coeFn_sub _ _),toReal_eLpNorm] at hs
    exact hs.trans (add_le_add hu le_rfl)
  have ht := tendsto_iff_dist_tendsto_zero.mp (puncture_limit hk i f.val)
  have hv : Tendsto (fun n => moment 2 (u n - g)) atTop (𝓝 0) := by
    simp only [moment,Nat.cast_ofNat,Submodule.coe_sub,← toReal_eLpNorm]
    simp only [dist_eq_norm,Lp.norm_def] at ht
    exact ht
  have hu := hv.mul_const (D^(p-1))
  rw [zero_mul] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds (show 0 < ε^p by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lpNorm_nonneg]
  apply lt_of_pow_lt_pow_left₀ p hε.le
  exact (Moment.interpolate hp (regular_moment (u n-g) (2*p))).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (moment_nonneg _ _) (hm n) _) (moment_nonneg _ _)) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
