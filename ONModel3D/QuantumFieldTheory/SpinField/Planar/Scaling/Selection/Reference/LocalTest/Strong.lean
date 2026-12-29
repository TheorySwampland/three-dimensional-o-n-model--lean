module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Mass

/-! All finite moments form a common limit class for multiplication and local conditioning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

/-- Coefficient limits in each finite moment, without a choice of representative. -/
def Strong (hk : K.push q = q) (u : ℕ → regular hk) (f : regular hk) : Prop :=
  ∀ p : ℕ, 2 ≤ p → Tendsto (fun n => lpNorm (u n - f).val p q.toMeasure) atTop (𝓝 0)

namespace Strong

variable {u v : ℕ → regular hk} {f g : regular hk}

theorem fixed (f : regular hk) : Strong hk (fun _ => f) f := by
  intro p _
  simp only [sub_self,Submodule.coe_zero]
  rw [show lpNorm (⇑(0 : Hilbert q)) p q.toMeasure = 0 from by
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),eLpNorm_zero,ENNReal.toReal_zero]]
  exact tendsto_const_nhds

theorem plus (h : Strong hk u f) (k : Strong hk v g) :
    Strong hk (u+v) (f+g) := by
  intro p hp
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_)
    (by simpa only [add_zero] using (h p hp).add (k p hp))
  rw [Pi.add_apply,add_sub_add_comm,Submodule.coe_add,← toReal_eLpNorm,
    eLpNorm_congr_ae (Lp.coeFn_add _ _),toReal_eLpNorm]
  exact lpNorm_add_le (regular_moment _ p) (by exact_mod_cast (show 1 ≤ p by omega))

theorem scaled (h : Strong hk u f) (r : ℝ) : Strong hk (r • u) (r • f) := by
  intro p hp
  have he (n : ℕ) : lpNorm ((r • u) n - r • f).val p q.toMeasure =
      ‖r‖ * lpNorm (u n - f).val p q.toMeasure := by
    change lpNorm (r • u n - r • f : regular hk).val p q.toMeasure = _
    rw [← smul_sub r (u n) f,Submodule.coe_smul_of_tower,← toReal_eLpNorm,
      eLpNorm_congr_ae (Lp.coeFn_smul r _),toReal_eLpNorm,lpNorm_const_smul]
    exact congrArg (· * _) (show (‖r‖₊:ℝ) = _ from rfl)
  simp_rw [he]
  simpa only [mul_zero] using (h p hp).const_mul ‖r‖

theorem projected (h : Strong hk u f) (e : Estimates hk) (i : Site) :
    Strong hk (fun n => eliminate e i (u n)) (eliminate e i f) := by
  intro p hp
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) (h p hp)
  rw [← map_sub]
  exact ENNReal.toReal_mono (regular_moment _ p).eLpNorm_ne_top
    (condition_moment (hk := hk) i _ _ (by omega))

theorem product_le (f g : regular hk) (p : ℕ) :
    lpNorm (times f g).val p q.toMeasure ≤
      lpNorm f.val (↑(2*p:ℕ)) q.toMeasure * lpNorm g.val (↑(2*p:ℕ)) q.toMeasure := by
  have := doubled p
  have hmul : eLpNorm (⇑f.val * ⇑g.val) p q.toMeasure ≤
      eLpNorm f.val (↑(2*p:ℕ)) q.toMeasure * eLpNorm g.val (↑(2*p:ℕ)) q.toMeasure :=
    eLpNorm_smul_le_mul_eLpNorm (Lp.memLp f.val).aestronglyMeasurable (Lp.memLp g.val).aestronglyMeasurable
  simp only [← toReal_eLpNorm,eLpNorm_congr_ae (times_ae f g),← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (regular_moment f _).eLpNorm_ne_top (regular_moment g _).eLpNorm_ne_top) hmul

theorem bound (u : regular hk) (p : ℕ) (hp : 2 ≤ p) :
    lpNorm u.val p q.toMeasure ≤ lpNorm (u-f).val p q.toMeasure + lpNorm f.val p q.toMeasure := by
  have he := lpNorm_sub_le (regular_moment (u-f) p)
    (g := -⇑f.val) (by exact_mod_cast (show 1 ≤ p by omega))
  rw [sub_neg_eq_add,lpNorm_neg] at he
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae (Lp.coeFn_add _ _),toReal_eLpNorm] at he
  change lpNorm (((u-f)+f).val) p q.toMeasure ≤ _ at he
  rwa [sub_add_cancel] at he

theorem product (h : Strong hk u f) (k : Strong hk v g) :
    Strong hk (fun n => times (u n) (v n)) (times f g) := by
  intro p hp
  have hu := (h (2*p) (by omega)).mul ((k (2*p) (by omega)).add_const
    (lpNorm g.val (↑(2*p:ℕ)) q.toMeasure))
  have hv := (k (2*p) (by omega)).mul_const (lpNorm f.val (↑(2*p:ℕ)) q.toMeasure)
  rw [zero_mul] at hu hv
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_)
    (by simpa only [add_zero] using hu.add hv)
  have he : times (u n) (v n) - times f g =
      times (u n - f) (v n) + times (v n - g) f := by
    rw [times_comm (u n - f),times_comm (v n - g)]
    change _ = multiply (v n) (_ - _) + multiply f (_ - _)
    rw [map_sub,map_sub]
    change _ = times (v n) (u n) - times (v n) f + (times f (v n) - times f g)
    rw [times_comm (v n),times_comm (v n) f,sub_add_sub_cancel]
  rw [he,Submodule.coe_add,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add _ _),toReal_eLpNorm]
  refine (lpNorm_add_le (regular_moment _ p) (by exact_mod_cast (show 1 ≤ p by omega))).trans
    (add_le_add ((product_le _ _ _).trans ?_) (product_le _ _ _))
  exact mul_le_mul_of_nonneg_left (bound _ _ (by omega)) lpNorm_nonneg

end Strong

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
