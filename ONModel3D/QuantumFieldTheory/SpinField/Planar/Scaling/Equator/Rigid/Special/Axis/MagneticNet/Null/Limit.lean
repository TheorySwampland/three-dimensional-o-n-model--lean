module

public import UniqueCFT.Analysis.Normal.Limit
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Schwarz

/-! The scalar spectral tubes can narrow with the lattice band.
Take one ultralimit on the open limiting tube, retaining convergence
at points that move with the integer mesh. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Filter Set Metric UniqueCFT.NormalFamily
open scoped Topology

abbrev Triple := ℂ × ℂ × ℂ

def tube (p : ℝ) : Set Triple :=
  {z | p * Real.sqrt (z.2.1.im ^ 2 + z.2.2.im ^ 2) < z.1.re}

theorem tube_open (p : ℝ) : IsOpen (tube p) :=
  isOpen_lt (by fun_prop) (by fun_prop)

variable {ι : Type*} {U : Ultrafilter ι} {p B : ι → ℝ} {q C : ℝ}
    {F : ι → Triple → ℂ}

private theorem tube_ball (hp : Tendsto p U (𝓝 q)) {z : Triple} (hz : z ∈ tube q) :
    ∃ r > 0, ∀ᶠ i in U, ball z r ⊆ tube (p i) := by
  have ho : IsOpen {a : ℝ × Triple | a.2 ∈ tube a.1} :=
    isOpen_lt (show Continuous (fun a : ℝ × Triple => a.1 *
      Real.sqrt (a.2.2.1.im ^ 2 + a.2.2.2.im ^ 2)) by fun_prop)
      (show Continuous (fun a : ℝ × Triple => a.2.1.re) by fun_prop)
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds
    (show (q,z) ∈ {a : ℝ × Triple | a.2 ∈ tube a.1} from hz))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨r,hr,?_⟩
  filter_upwards [hp hu] with i hi
  exact fun w hw => h (show (p i,w) ∈ u ×ˢ v from ⟨hi,hs hw⟩)

private theorem tube_point (hp : Tendsto p U (𝓝 q)) (hb : Tendsto B U (𝓝 C))
    (h : ∀ i, ∀ z ∈ tube (p i), ‖F i z‖ ≤ B i) {z : Triple} (hz : z ∈ tube q) :
    Tendsto (fun i => F i z) U (𝓝 (limUnder (U : Filter ι) fun i => F i z)) ∧
      ‖limUnder (U : Filter ι) (fun i => F i z)‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := tube_ball hp hz
  have he : ∀ᶠ i in U, ‖F i z‖ ≤ B i := hs.mono fun i hi => h i z (hi (mem_ball_self hr))
  have hk : ∀ᶠ i in U, F i z ∈ closedBall (0:ℂ) (C+1) := by
    filter_upwards [he,hb.eventually_le_const (lt_add_one C)] with i hi hj
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hi.trans hj)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (U.map fun i => F i z) hk
  have ht := tendsto_nhds_limUnder (g := fun i => F i z) (f := (U : Filter ι)) ⟨x,hx⟩
  exact ⟨ht,le_of_tendsto_of_tendsto ht.norm hb he⟩

theorem tube_limit (hp : Tendsto p U (𝓝 q)) (hb : Tendsto B U (𝓝 C))
    (hd : ∀ i, DifferentiableOn ℂ (F i) (tube (p i)))
    (h : ∀ i, ∀ z ∈ tube (p i), ‖F i z‖ ≤ B i) :
    ∃ g : Triple → ℂ, DifferentiableOn ℂ g (tube q) ∧ (∀ z ∈ tube q, ‖g z‖ ≤ C) ∧
      ∀ z ∈ tube q, ∀ y : ι → Triple, Tendsto y U (𝓝 z) →
        Tendsto (fun i => F i (y i)) U (𝓝 (g z)) := by
  classical
  let g (z : Triple) := limUnder (U : Filter ι) fun i => F i z
  have ht (z : Triple) (hz : z ∈ tube q) : Tendsto (fun i => F i z) U (𝓝 (g z)) :=
    (tube_point hp hb h hz).1
  have hs (z : Triple) (hz : z ∈ tube q) :
      ∃ r > 0, ball z r ⊆ tube q ∧ ∀ᶠ i in U, ball z r ⊆ tube (p i) ∧ B i ≤ C+1 := by
    obtain ⟨r,hr,ha⟩ := tube_ball hp hz
    obtain ⟨s,hs,hs'⟩ := Metric.isOpen_iff.mp (tube_open q) z hz
    refine ⟨min r s,lt_min hr hs,(ball_subset_ball (min_le_right _ _)).trans hs',?_⟩
    filter_upwards [ha,hb.eventually_le_const (lt_add_one C)] with i hi hj
    exact ⟨(ball_subset_ball (min_le_left _ _)).trans hi,hj⟩
  refine ⟨g,?_,fun _ hz => (tube_point hp hb h hz).2,?_⟩
  · intro z hz
    obtain ⟨r,hr,ha,hh⟩ := hs z hz
    let P (i : ι) := ball z r ⊆ tube (p i) ∧ B i ≤ C+1
    obtain ⟨j,hj⟩ := hh.exists
    let k (i : ι) := if P i then i else j
    have hk (i) : P (k i) := by
      unfold k
      split
      · assumption
      · exact hj
    apply DifferentiableAt.differentiableWithinAt
    refine (limit_ball (Q := fun i => F (k i)) (l := (U : Filter ι)) hr
      (fun i => (hd _).mono (hk i).1)
      (fun i x hx => (h _ _ ((hk i).1 hx)).trans (hk i).2)
      (f := g) ?_).1
    intro x hx
    apply (ht x (ha hx)).congr'
    filter_upwards [hh] with i hi
    rw [show k i = i from ite_eq_left (show P i from hi)]
  · intro z hz y hy
    obtain ⟨r,hr,_,hh⟩ := hs z hz
    have ht' := tendsto_iff_dist_tendsto_zero.mp (ht z hz)
    have hy' := (tendsto_iff_dist_tendsto_zero.mp hy).const_mul (2*(C+1)/r)
    rw [mul_zero] at hy'
    have hi := hy'.add ht'
    rw [zero_add] at hi
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hi
    filter_upwards [hh,hy (ball_mem_nhds z hr)] with i hi' hyi
    apply (dist_triangle _ (F i z) _).trans
    exact add_le_add (Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd i).mono hi'.1)
      (image_ball hr (fun x hx => (h i x (hi'.1 hx)).trans hi'.2)) hyi) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
