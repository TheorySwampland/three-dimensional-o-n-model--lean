module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Impulse
public import UniqueCFT.Geometry.LoopObservation

/-! Sampled arc and disk entropies at two measurable, bounded
radii. The bound uses the finite set of lattice sites accessible
at this mesh, so it imposes no uniform estimate in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R r d : Ω → ℝ} {S : Finset Sweep.Site → ℝ}

theorem sample (S : Finset Sweep.Site → ℝ) {W : Ω → Set ℂ} (hw : ∀ x, Sweep.Window (W x))
    (hm : MeasurableSet {x : Ω × ℂ | x.2 ∈ W x.1}) {D : ℝ}
    (hd : ∀ᵐ x ∂μ, W x ⊆ ball 0 D) : Observed μ (fun x => Sweep.average S (W x)) := by
  have hs : Measurable (fun q : Ω × (Circle × ℂ) => sites q.2 (W q.1)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [mem_sites (hw _).bounded]
    exact measurableSet_setOfPred.mp
      ((measurable_fst.prodMk ((measurable_position i).comp measurable_snd)) hm)
  have hf : Measurable (fun q : Ω × (Circle × ℂ) => S (sites q.2 (W q.1))) :=
    (measurable_of_countable S).comp hs
  refine ⟨hf.stronglyMeasurable.integral_prod_right.measurable,?_⟩
  obtain ⟨U,hU⟩ := uniform_box (isBounded_ball (x := (0:ℂ)) (r := D))
  obtain ⟨C,hC⟩ := (U.powerset.finite_toSet.image (fun t => ‖S t‖)).bddAbove
  refine ⟨C,?_⟩
  filter_upwards [hd] with x hx
  rw [← Real.norm_eq_abs,Sweep.average]
  refine (norm_integral_le_of_norm_le (integrable_const C) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_cell] with ω hω
  exact hC (mem_image_of_mem _ (Finset.mem_powerset.mpr
    ((sites_mono isBounded_ball hx ω).trans (hU ω hω))))

theorem disk (S : Finset Sweep.Site → ℝ) (hr : Observed μ r) :
    Observed μ (fun x => diskCost S (r x)) := by
  obtain ⟨D,hD⟩ := hr.bounded
  refine sample S (fun _ => window_ball _ _) ?_
    (hD.mono fun x hx => ball_subset_ball ((le_abs_self _).trans hx))
  exact measurableSet_lt (measurable_snd.dist measurable_const) (hr.measurable.comp measurable_fst)

theorem arc (S : Finset Sweep.Site → ℝ) (hd : Observed μ d) (hr : Observed μ r) (u : ℝ) :
    Observed μ (fun x => entropy S (d x) (r x) u) := by
  obtain ⟨A,hA⟩ := hd.bounded
  obtain ⟨B,hB⟩ := hr.bounded
  refine sample S (W := fun x => region (d x) (r x) 0 u) (fun _ => window ..) ?_ (D := A+B) ?_
  · have ho : IsOpen {q : (ℝ × ℝ) × ℂ | q.2 ∈ region q.1.1 q.1.2 0 u} := by
      simp only [ArcLoop.mem,ofPred_exists]
      apply isOpen_iUnion
      intro θ
      rw [ofPred_and]
      apply IsOpen.inter isOpen_const
      exact isOpen_lt (continuous_snd.dist
        ((Complex.continuous_ofReal.comp continuous_fst.fst).mul continuous_const)) continuous_fst.snd
    exact (((hd.measurable.prodMk hr.measurable).comp measurable_fst).prodMk measurable_snd)
      ho.measurableSet
  filter_upwards [hA,hB] with x hx hy z hz
  obtain ⟨θ,_,ht⟩ := ArcLoop.mem.mp hz
  apply mem_ball.mpr
  apply (dist_triangle z (orbit (d x) θ) 0).trans_lt
  rw [dist_zero_right,orbit,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs]
  unfold orbit at ht
  linarith only [hx,hy,le_abs_self (r x),ht]

theorem impulse_observed (S : Finset Sweep.Site → ℝ) (hR : Observed μ R) (hr : Observed μ r) :
    Observed μ (fun x => impulse S (R x) (r x)) :=
  ((disk S hR).add (disk S (hR.add ((Observed.const _ 2).mul hr)))).sub
    ((Observed.const _ 16).mul ((arc S (hR.add hr) hr _).sub (arc S (hR.add hr) hr _)))

theorem value_observed (S : Finset Sweep.Site → ℝ) (hR : Observed μ R)
    (hr : Observed μ r) (n : ℕ) :
    Observed μ (fun x => Lattice.value S (R x) (r x) n) :=
  ((disk S hR).add (disk S (hR.add ((Observed.const _ 2).mul hr)))).sub
    ((Observed.const _ (16*n)).mul ((arc S (hR.add hr) hr _).sub (arc S (hR.add hr) hr _)))

theorem cap_observed (S : Finset Sweep.Site → ℝ) (hR : Observed μ R)
    (hr : Observed μ r) (n : ℕ) :
    Observed μ (fun x => cap S (R x) (r x) n) :=
  (impulse_observed S hR hr).sub (value_observed S hR hr _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
