module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Exception

/-! A bounded primitive for the two near-face errors. Integrating the
primitive difference uses only the endpoint marginals, independently of
the chosen ordered plan, centerstep/velocity.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset MeasureTheory
open Transport (point point_mem IsPlan)
open Coordinate (phi phi_eq_one)
open Split (Box law avg plus minus plus_weight minus_weight)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b h s : ℝ} {d : V → ℝ} {z : (V → ℝ) × (V → ℝ)} {i : V}
local notation "P" => ((V → ℝ) × (V → ℝ))

omit [DecidableEq V] in
theorem cutoff_le_gap (hb : 0 < b) (hh : h ≤ b) (d : V → ℝ) (ho : z.2 ≤ z.1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hi : i ∉ bad h z) :
    (z.1 i - z.2 i) * (1 - phi b (d i) (point s z i) ^ 2) ≤ gap b d z i := by
  have hx := ho i
  have he := (notMem_bad hi).1
  obtain ⟨hl, hu⟩ := point_between ho hs i
  have hsub := mul_le_of_le_one_right (sub_nonneg.mpr hx)
    (sub_le_self 1 (sq_nonneg (phi b (d i) (point s z i))))
  by_cases hx' : z.1 i ≤ 2*b
  · refine hsub.trans ?_
    rw [gap, min_eq_left hx', min_eq_left (hx.trans hx')]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (min_le_min ((sub_le_sub_left ho d) i) le_rfl))
  by_cases hy' : (d-z.2) i ≤ 2*b
  · refine hsub.trans ?_
    rw [gap, min_eq_left hy', min_eq_left (((sub_le_sub_left ho d) i).trans hy'),
      Pi.sub_apply, Pi.sub_apply]
    linarith only [min_le_min hx (le_refl (2*b))]
  rw [Pi.sub_apply] at hy'
  rw [phi_eq_one hb (show b ≤ point s z i by linarith) (by linarith), one_pow, sub_self,
    mul_zero]
  exact gap_nonneg b d ho i

def cap (b : ℝ) (d : V → ℝ) (i : V) (w : V → ℝ) : ℝ :=
  min (w i) (2*b) - min ((d-w) i) (2*b)

omit [Fintype V] [DecidableEq V] in
theorem continuous_cap (b : ℝ) (d : V → ℝ) (i : V) : Continuous (cap b d i) := by
  unfold cap
  fun_prop

omit [Fintype V] [DecidableEq V] in
theorem gap_eq (b : ℝ) (d : V → ℝ) (z : P) (i : V) :
    gap b d z i = cap b d i z.1 - cap b d i z.2 := by
  unfold gap cap
  ring

variable {π : Measure ((V → ℝ) × (V → ℝ))}

theorem gap_integral (h : Network u v J D) (hd : Box d) (t : E → ℝ) (b : ℝ)
    (hπ : IsPlan (law d (plus u v J t d)) (law d (minus u v J t d)) π) (i : V) :
    Integrable (fun z => gap b d z i) π ∧
      (∫ z, gap b d z i ∂π) = 2 * avg d (plus u v J t d) (cap b d i) := by
  have hp := plus_weight u v h.strength t d
  have hq := minus_weight u v h.strength t d
  have hc := continuous_cap b d i
  have hi := hπ.integrable_fst (hp.integrable hd hc.continuousOn)
  have hj := hπ.integrable_snd (hq.integrable hd hc.continuousOn)
  have hm : avg d (minus u v J t d) (cap b d i) = -avg d (plus u v J t d) (cap b d i) := by
    have he (w : V → ℝ) : cap b d i (d - w) = -cap b d i w := by
      rw [cap, sub_sub_cancel, cap, neg_sub]
    unfold minus; rw [hp.avg_flip hd hc]
    simp only [he, Split.avg_neg]
  simp only [gap_eq]
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, hπ.integral_fst hc.aestronglyMeasurable,
    hπ.integral_snd hc.aestronglyMeasurable]
  change avg d (plus u v J t d) (cap b d i) - avg d (minus u v J t d) (cap b d i) = _
  rw [hm]
  ring

theorem edge_integral (h : Network u v J D) (hd : Box d) (t : E → ℝ) (b : ℝ)
    (hπ : IsPlan (law d (plus u v J t d)) (law d (minus u v J t d)) π) :
    (∫ z, edge b d z ∂π) = 2 * ∑ i, avg d (plus u v J t d)
      (fun w => min (w i) (2*b) - min ((d-w) i) (2*b)) := by
  unfold edge; rw [integral_finsetSum _ (fun i _ => (gap_integral h hd t b hπ i).1), mul_sum]
  exact sum_congr rfl fun i _ => (gap_integral h hd t b hπ i).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
