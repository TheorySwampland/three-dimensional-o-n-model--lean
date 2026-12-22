module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Result

/-! Keep the six observation windows fixed while the free volume grows. Each is paid by a reflected axial correlation in the full state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open Filter MeasureTheory
open Threshold
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {o x y : Site} {r R : ℕ} {Λ : Finset Site} {a b : ↥Λ}
local notation "g" => freeGraph betaChi_pos.le Λ
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeLaw)

theorem reflected_face (hν : IsFreeBoundaryState betaChi ν) (hx : x-o ∈ box r)
    (hr : 2*r ≤ R) (e : Side) :
    spinTwoPoint ν (axisReflection e.1 (2*level o R e) x - x) ≤ axial ν R := by
  refine (twoPoint_le_axial hν _ e.1).trans (axial_antitone hν ?_)
  simpa only [Pi.sub_apply,axisReflection,Function.update_self] using (face_gap hx hr e).le

theorem eventually_overlap (hν : IsFreeBoundaryState betaChi ν) (hx : x-o ∈ box r)
    (hr : 2*r ≤ R) (e : Side) (i : Fin 2) :
    ∀ᶠ V : Finset Site in atTop,
      Face.overlap (freeLaw betaChi V) (face o R e) i x x ≤ axial ν R := by
  have he : ∀ z ∈ face o R e, z e.1 = level o R e := fun _ hz => (face_mem.mp hz).2
  have ht := Face.tendsto_overlap_at_chi hν (Ω := id) (l := atTop)
    (fun s => eventually_ge_atTop s) (face o R e) i x x
  have hl := (Face.overlap_self_le hν he i x).trans
    (div_le_div_of_nonneg_right (reflected_face hν hx hr e) zero_le_two)
  exact (ht.eventually (gt_mem_nhds (hl.trans_lt (half_lt_self (axial_pos hν R))))).mono
    fun _ h => h.le

theorem eventually_face (hν : IsFreeBoundaryState betaChi ν)
    (hx : x-o ∈ box r) (hy : y-o ∈ box r) (hr : 2*r ≤ R) (e : Side) :
    ∀ᶠ V : Finset Site in atTop, ∀ a b : ↥V, a.val = x → b.val = y →
      through (freeGraph betaChi_pos.le V) (observedSites V (face o R e)) a b ≤
        ENNReal.ofReal (2*axial ν R) := by
  filter_upwards [eventually_all.mpr (eventually_overlap hν hx hr e),
    eventually_all.mpr (eventually_overlap hν hy hr e)] with V ha hb
  intro a b ea eb
  subst x y
  exact through_bound _ _ _ a b (inner_notMem hx hr e) (inner_notMem hy hr e) fun i => by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact ⟨ha i,hb i⟩

def kept (o : Site) (R : ℕ) (a b : ↥Λ) (w : List ↥Λ) :=
  if ∀ j ∈ w, j.val-o ∈ box R then ordinary g 1 a b w else 0

theorem union_bound (ha : a.val-o ∈ box R) (b : ↥Λ) (w : List ↥Λ) :
    ordinary g 1 a b w ≤ kept o R a b w +
      ∑ e : Side, visits g (observedSites Λ (face o R e)) a b w := by
  by_cases hh : ∀ j ∈ w, j.val-o ∈ box R
  · rw [kept,ite_eq_left hh]
    exact le_self_add
  by_cases hw : ordinary g 1 a b w = 0
  · rw [hw]
    exact zero_le
  obtain ⟨e,j,hj,he⟩ := escape ha hw hh
  refine (le_trans ?_ (Finset.single_le_sum (f := fun e : Side =>
    visits g (observedSites Λ (face o R e)) a b w) (fun _ _ => zero_le)
    (Finset.mem_univ e))).trans le_add_self
  rw [visits,ite_eq_right (show ¬∀ i ∈ w, i ∉ observedSites Λ (face o R e) from
    fun hn => hn j hj ((mem_observedSites _ _ _).mpr he))]

theorem six_faces (hν : IsFreeBoundaryState betaChi ν)
    (hx : x-o ∈ box r) (hy : y-o ∈ box r) (hr : 2*r ≤ R) :
    ∀ᶠ V : Finset Site in atTop, ∀ a b : ↥V, a.val = x → b.val = y →
      ENNReal.ofReal (response (freeGraph betaChi_pos.le V) 1 a b) ≤
        (∑' w, kept o R a b w) + ENNReal.ofReal (12 * axial ν R) := by
  have hx' : x-o ∈ box R := by
    rw [box_mem_iff] at hx ⊢
    exact fun i => by have := hx i; omega
  filter_upwards [eventually_all.mpr (eventually_face hν hx hy hr)] with V h
  intro a b ea eb
  rw [← ordinary_total _ zero_le_one]
  refine (tsum_le_tsum (union_bound (ea.symm ▸ hx' : a.val-o ∈ box R) b)).trans ?_
  rw [tsum_add,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine add_le_add le_rfl ?_
  refine le_trans (Finset.sum_le_sum (fun e _ => h e a b ea eb)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    mul_nonneg zero_le_two (axial_nonneg hν R))]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Side = 6 by decide,nsmul_eq_mul]
  norm_num
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
