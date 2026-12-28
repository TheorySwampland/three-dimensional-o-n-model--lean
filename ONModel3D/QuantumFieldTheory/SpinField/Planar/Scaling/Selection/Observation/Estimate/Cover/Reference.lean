module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The masks of both experiments are bounded at fixed physical
radius. In particular the pair estimate has no inverse power of
the distance between reference points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Sizes

open Critical

variable {n m k : ℕ} {a : Spacing} {s h X : ℝ} (u : Sizes a s h m)
    {j : Fin 3} {z : Site}

include u

theorem pair_vector {x : Fin 2 → Site} {v : Flow 2}
    (p : Layout m (pairRadius a h x) (horizon a s) x)
    (hv : v x = pairFlow a (wordRadius a h) (pairRadius a h x) x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ X) (hc : (unpack k).2 = .inl j)
    (hz : z ∈ offsets a m (horizon a s) (unpack k).1) (i : Fin 2) :
    |mask a m (horizon a s) (by decide : 0 < 2) v x i k z| ≤ 4096 * (1+X/h) := by
  have ha : 0 < a.val := a.property
  have hh := u.positive.trans_le u.fixed
  have hX : 0 ≤ X := (mul_nonneg ha.le (norm_nonneg _)).trans (hx i)
  have hu := div_nonneg hX hh.le
  have hs : Plateau a (pairRadius a h x) x (v x) := by
    rw [hv]
    exact fun _ j _ h' => pairFlow_near a p u.outer (min_le_left ..) (min_le_right ..) h' j
  by_cases he : z ∈ box (pairRadius a h x)
  · exact (p.mask_near_le _ hs hz he i).trans (by linarith only [hu])
  have hd : a.val * ‖z‖ ≤ radius a (unpack k).1 :=
    (offset_bounds hz).1.trans (le_max_right ..)
  have hr := (mul_nonneg ha.le (norm_nonneg z)).trans hd
  apply mask_of_radial _ hc (by positivity)
  rw [hv]
  rcases lt_or_ge (32 * ‖z‖) (wordRadius a h : ℝ) with ht|ht
  · exact (tight_radial a _ i j (pair_tight p.wide he ht) ht).trans
      (mul_le_mul (by linarith only [hu]) hd (by positivity) (by positivity))
  have hl : h ≤ 64 * radius a (unpack k).1 := by
    linarith only [u.word_bounds.1,mul_le_mul_of_nonneg_left ht ha.le,hd]
  have hb : X ≤ (X/h) * (64 * radius a (unpack k).1) :=
    (div_mul_cancel₀ X hh.ne').symm.le.trans (mul_le_mul_of_nonneg_left hl hu)
  refine (pair_radial a _ _ hx i j z).trans ?_
  linarith only [hd,hb,hr,mul_nonneg hu hr]

theorem word_vector {x : Fin n → Site} {v : Flow n}
    (p : Layout m (wordRadius a h) (horizon a s) x) (hn : 0 < n)
    (hv : v x = Ward.flow a (wordRadius a h) x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ X) (hc : (unpack k).2 = .inl j)
    (hz : z ∈ offsets a m (horizon a s) (unpack k).1) (i : Fin n) :
    |mask a m (horizon a s) hn v x i k z| ≤ 1 + 2 * (1+12*n) * (X/h) := by
  have ha : 0 < a.val := a.property
  have hh := u.positive.trans_le u.fixed
  have hX : 0 ≤ X := (mul_nonneg ha.le (norm_nonneg _)).trans (hx i)
  by_cases he : z ∈ box (wordRadius a h)
  · have hs : Plateau a (wordRadius a h) x (v x) := by
      rw [hv]
      exact fun _ j _ h' => Ward.flow_near a p h' j
    exact (p.mask_near_le hn hs hz he i).trans (le_add_of_nonneg_right (by positivity))
  have hd : a.val * ‖z‖ ≤ radius a (unpack k).1 :=
    (offset_bounds hz).1.trans (le_max_right ..)
  have hl : h/2 ≤ radius a (unpack k).1 := u.word_bounds.1.trans
    ((mul_le_mul_of_nonneg_left (lt_of_not_ge (mt mem_box_norm.mpr he)).le ha.le).trans hd)
  refine (mask_vector hn hv hx hc hz i).trans (add_le_add le_rfl ?_)
  refine (div_le_div_of_nonneg_left (by positivity) (half_pos hh) hl).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Sizes
