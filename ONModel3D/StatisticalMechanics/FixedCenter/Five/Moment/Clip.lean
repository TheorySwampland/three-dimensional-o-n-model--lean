module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Markov

/-! Order controls the symmetric clipping test by the full displacement.
Passing to shares keeps the cap parameter in the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Split MeasureTheory Set
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J : E → ℝ} {d : V → ℝ}

def clip (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (c : ℝ) :=
  avg d (plus u v J s d) (fun w => min (w i) c - min ((d-w) i) c)

def clipMass (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (a : ℝ) :=
  ∫ q, plus u v J s d (x d q) * cap a (q i).val

variable (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (hd : Box d) (i : V)
include hJ hd

private theorem reflected_test {g : ℝ → ℝ} (hc : Continuous g) (hm : Monotone g) :
    0 ≤ avg d (plus u v J s d) (fun w => g (w i) - g ((d-w) i)) := by
  have hf := plus_weight u v hJ s d
  have hg : Continuous (fun w : V → ℝ => g (w i)) := hc.comp (continuous_apply i)
  have he := avg_cross hd hf (minus_weight u v hJ s d) (plus_cross u v hJ s d) hg
    (fun _ _ h => hm (h i))
  unfold minus at he
  rw [hf.avg_flip hd hg] at he
  rw [hf.sub (W := fun w => g ((d-w) i)) hd hg.continuousOn (by fun_prop)]
  exact sub_nonneg.mpr he

theorem clip_mem (c : ℝ) : clip u v J s d i c ∈ Icc 0 (shift u v J s d i) := by
  have hf := plus_weight u v hJ s d
  refine ⟨reflected_test u v hJ s hd i (g := fun z => min z c)
    (continuous_id.min continuous_const) (fun _ _ h => min_le_min h le_rfl), ?_⟩
  let g (z : ℝ) := z - min z c
  have hg : Monotone g := by
    intro z w h
    unfold g
    rcases le_total w c with hw | hw
    · rw [min_eq_left hw, min_eq_left (h.trans hw), sub_self, sub_self]
    rcases le_total z c with hz | hz
    · rw [min_eq_left hz, min_eq_right hw, sub_self]
      exact sub_nonneg.mpr hw
    rw [min_eq_right hz, min_eq_right hw]
    exact sub_le_sub h le_rfl
  have he := reflected_test u v hJ s hd i (by unfold g; fun_prop) hg
  have hid (w : V → ℝ) : g (w i) - g ((d-w) i) =
      2*w i - d i - (min (w i) c - min ((d-w) i) c) := by
    unfold g
    rw [Pi.sub_apply]
    ring
  simp only [hid] at he
  rw [hf.sub (U := fun w => 2*w i - d i)
    (W := fun w => min (w i) c - min ((d-w) i) c) hd (by fun_prop) (by fun_prop)] at he
  exact sub_nonneg.mp he

theorem shift_le : shift u v J s d i ≤ d i := by
  have hf := plus_weight u v hJ s d
  refine (hf.mono (U := fun w => 2*w i - d i) (W := fun _ => d i) hd
    (by fun_prop) continuousOn_const ?_).trans_eq (hf.const hd _)
  intro w hw
  linarith only [hw.2 i]

theorem mass_clip (a : ℝ) :
    mass d (plus u v J s d) * clip u v J s d i (d i * a) = d i * clipMass u v J s d i a := by
  rw [clip, mass_avg u v hJ s hd (by fun_prop), clipMass, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [Pi.sub_apply, x, cap]
  rw [mul_left_comm, mul_sub (d i), mul_min_of_nonneg _ _ (hd.pos i).le, mul_min_of_nonneg _ _ (hd.pos i).le,
    mul_one_sub]

theorem clipMass_mem (a : ℝ) : clipMass u v J s d i a ∈ Icc 0 (imbalance u v J s d i) := by
  have hc := clip_mem u v hJ s hd i (d i * a)
  have hm := mass_pos hJ u v s d
  constructor
  · refine nonneg_of_mul_nonneg_right ?_ (hd.pos i)
    rw [← mass_clip u v hJ s hd]
    exact mul_nonneg hm.le hc.1
  · refine le_of_mul_le_mul_left ?_ (hd.pos i)
    rw [← mass_clip u v hJ s hd, ← mass_shift u v hJ s hd]
    exact mul_le_mul_of_nonneg_left hc.2 hm.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
