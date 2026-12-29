module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Section.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Vertical range and containment of a section box -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section

open Set Tent
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {i j : ℕ}

theorem span (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hd : 0 < d) (hL : d ≤ L) {v : ℝ}
    (hu : |u-x| < d) (hv : |v-x| < d) :
    |f u-f v| ≤ 3*K*|u-v| := by
  simpa only [add_sub_cancel,sub_sub_sub_cancel_right] using
    h.lipschitz hK (abs_le.mp hu.le) (abs_le.mp hv.le) (hd.trans_le hL) hL

theorem skew (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hu : |u-x| < d) (j : ℕ) :
    |base f L d M x j u-f u| ≤ 4*M*(d-|u-x|) := by
  have hM' : 0 ≤ M := by linarith only [hK,hM]
  obtain ⟨k,γ,hγ,hi⟩ := exists_piece hd hu
  have hdist : γ*(u-x) = |u-x| := by
    rw [← abs_of_nonneg ((node_nonneg hd k).trans hi.1),abs_mul]
    rcases hγ with rfl|rfl <;> simp
  have ht := scale_pos hd k
  have hl : scale d k ≤ 2*(d-|u-x|) := by
    have hu' := hi.2
    rw [hdist,node,scale_succ] at hu'
    linarith only [hu']
  have hm := between h hK hM hd hL hγ hi
  have hL' := hd.trans_le hL
  have he : 0 ≤ (1+K)*(scale d k)^2/L := by positivity
  have hb : graph f L d M x u - graph f L d (-M) x u ≤ 4*M*(d-|u-x|) := by
    refine (thickness hM' hL' hd hγ hi).trans ?_
    rw [div_le_iff₀ hL',sq,mul_assoc (4*M)]
    calc
      _ ≤ 2*M*((2*(d-|u-x|))*L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hl ((scale_le hd k).trans hL)
          ht.le (ht.le.trans hl)) (by positivity)
      _ = _ := by ring
  rw [abs_le]
  unfold base
  split <;> constructor <;> linarith only [hm.1,hm.2,hb,he]

theorem reach (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1) (j : ℕ)
    (hu : |u-center x d j σ| ≤ 2*scale d j/3) : |u-x| < d :=
  (abs_sub_le _ (center x d j σ) _).trans_lt
    (by linarith only [hu,center_bound (x := x) hd hσ j,scale_pos hd j])

theorem height (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (j : ℕ) (hσ : σ = 1 ∨ σ = -1) (v : ℝ)
    (hv : |v-center x d j σ| ≤ width d j + ratio K M * (factor K M * scale d j)) :
    |base f L d M x j v-f (center x d j σ)| ≤ factor K M * scale d j := by
  rw [margin hK hM] at hv
  have ht := scale_pos hd j
  have hr : |v-center x d j σ| ≤ 2*scale d j/3 := by
    linarith only [(width_bound hd j).2,hv,ht]
  have hx := reach hd hσ j hr
  have hc := center_bound (x := x) hd hσ j
  have hu : |center x d j σ-x| < d := by linarith only [hc,ht]
  have hl : d - |v-x| ≤ 2*scale d j := by
    by_cases hj : j = 0
    · rw [hj,scale_zero]; linarith only [hd,abs_nonneg (v-x)]
    have hg : |center x d j σ-x| = node d j + scale d j/4 := by
      rw [center,ite_eq_right hj,add_sub_cancel_left,abs_mul,abs_of_nonneg
        (add_nonneg (node_nonneg hd j) (div_nonneg ht.le (by norm_num)))]
      rcases hσ with rfl|rfl <;> simp
    have he := abs_sub_le (center x d j σ) v x
    rw [hg,abs_sub_comm (center _ _ _ _) v,node] at he
    linarith only [he,hr,ht]
  have hm : 0 ≤ M := by linarith only [hM,hK]
  refine (abs_sub_le _ (f v) _).trans ((add_le_add
    ((skew h hK hM hd hL hx j).trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    ((span h hK hd hL hx hu).trans (mul_le_mul_of_nonneg_left hr (by positivity)))).trans ?_)
  unfold factor
  linarith only [ht,mul_nonneg hm ht.le,mul_nonneg hK ht.le]

theorem subset (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (j : ℕ) (hσ : σ = 1 ∨ σ = -1) :
    box ⟨center x d j σ,f (center x d j σ)⟩ (width d j) (factor K M*scale d j) ⊆
    box ⟨x,f x⟩ d (2*factor K M*d) := by
  rintro z ⟨hz,hy⟩
  change |z.re-center x d j σ| < width d j at hz
  change |z.im-f (center x d j σ)| < factor K M*scale d j at hy
  have ht := scale_pos hd j
  have hc := center_bound (x := x) hd hσ j
  have hu : |center x d j σ-x| < d := by linarith only [hc,ht]
  have hv := span h hK hd hL hu (show |x-x| < d by simpa only [sub_self,abs_zero])
  have hF := zero_lt_one.trans_le (factor_ge hK hM)
  refine ⟨reach hd hσ j (by linarith only [ht,hz,(width_bound hd j).2]),?_⟩
  refine (abs_sub_le _ (f (center x d j σ)) _).trans_lt
    ((add_lt_add_of_lt_of_le (hy.trans_le (mul_le_mul_of_nonneg_left (scale_le hd j) hF.le))
      (hv.trans (mul_le_mul_of_nonneg_left hu.le (by positivity)))).trans_le ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold factor; linarith only [hK,hM]) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section
end
