module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Preserve
import Mathlib.Tactic

/-! On the support the logarithmic coordinate chart is valid. Away from
the support the extended functions are locally zero, so no singular radius
requires any differentiability assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Filter Elliptic
open scoped Topology ContDiff

variable {N : ℕ+} {V E : Type} [Fintype E] {G : Graph N V E}
    {p : Event N V E}

def Valid (G : Graph N V E) (p : Event N V E) :=
  Inside G p ∨ 1/4 < ‖p.2.2‖

theorem Bounded.valid {K b s : ℝ} {q : Base N V E} (hq : Bounded K q)
    (G : Graph N V E) (hb : 0 < b) (hK : b*K ≤ 1/8) (hs : s ∈ Ito.slab b) (x : Space E) :
    Valid G (q,s,x) := by
  rcases le_or_gt ‖x‖ (1/4) with hx | hx
  · exact Or.inl ⟨(half_pos hb).trans_le hs.1,
      hq.positive G hb hK hs (fun j => (Ito.coordinate_le x j).trans hx) true⟩
  exact Or.inr hx

theorem regular_cutoff (p : Event N V E) : RegularAt (fun _ z => cutoff E z.2) p :=
  RegularAt.of_fixed ((c1 (cutoff E).contDiff).comp contDiff_snd) p

theorem regular_cutoff_D [DecidableEq E] (p : Event N V E) (j : Index E) :
    RegularAt (fun _ z => D j (cutoff E) z.2) p :=
  RegularAt.of_fixed ((c1 (smooth_D (cutoff E).contDiff j)).comp contDiff_snd) p

theorem outside_regular {f : Base N V E → ℝ × Space E → ℝ}
    (ho : 1/4 < ‖p.2.2‖) (hf : ∀ q s x, 1/4 < ‖x‖ → f q (s,x) = 0) :
    RegularAt f p := by
  have hc : Continuous (fun z : Event N V E => ‖z.2.2‖) := by fun_prop
  refine (RegularAt.const 0 p).congr ?_
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ho)] with z hz
  exact (hf _ _ _ hz).symm

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem Inside.cut_product (h : Inside G p) (t : E → ℝ) (j : Index E) :
    Ito.grad (cutPressure G t p.1) p.2.1 p.2.2 j =
      cutoff E p.2.2 * Ito.grad (pressure G t p.1) p.2.1 p.2.2 j +
        pressure G t p.1 p.2.1 p.2.2 * D j (cutoff E) p.2.2 := by
  have hf := (c1 (cutoff E).contDiff).differentiable one_ne_zero p.2.2
  have hg : DifferentiableAt ℝ (pressure G t p.1 p.2.1) p.2.2 :=
    (h.regular_pressure t).spatial.differentiableAt
  unfold Ito.grad cutPressure D
  rw [fderiv_fun_mul hf hg]
  rfl

omit [DecidableEq V] in
theorem outside_gradient (G : Graph N V E) (t : E → ℝ) (q : Base N V E) (s : ℝ)
    {x : Space E} (ho : 1/4 < ‖x‖) (j : Index E) :
    Ito.grad (cutPressure G t q) s x j = 0 := by
  have he : cutPressure G t q s =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [cutoff_vanishes ho] with y hy
    simp only [cutPressure, hy, Pi.zero_apply, zero_mul]
  rw [Ito.grad, D, he.fderiv_eq, fderiv_const_apply]
  rfl

namespace Valid

theorem pressure_regular (h : Valid G p) (t : E → ℝ) :
    RegularAt (fun q z => cutPressure G t q z.1 z.2) p := by
  rcases h with hi | ho
  · exact (regular_cutoff p).mul (hi.regular_pressure t)
  exact outside_regular ho fun q s _ hx => (support G t q s hx.le).1

theorem field_regular (h : Valid G p) (t : E → ℝ) (j : Index E) :
    RegularAt (fun q z => cutField G t q z.1 z.2 j) p := by
  rcases h with hi | ho
  · exact (regular_cutoff p).mul (hi.regular_backward t j)
  exact outside_regular ho fun q s _ hx => congrFun (support G t q s hx.le).2 j

theorem gradient_regular (h : Valid G p) (t : E → ℝ) (j : Index E) :
    RegularAt (fun q z => Ito.grad (cutPressure G t q) z.1 z.2 j) p := by
  rcases h with hi | ho
  · refine (((regular_cutoff p).mul (hi.regular_gradient t j)).add
      ((hi.regular_pressure t).mul (regular_cutoff_D p j))).congr ?_
    filter_upwards [hi.nearby] with z hz
    exact (hz.cut_product t j).symm
  exact outside_regular ho fun q s _ hx => outside_gradient G t q s hx j

end Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
