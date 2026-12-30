module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Boundary
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic.FinCases

/-! Arbitrarily small rapidity windows fit into the unit diamond.
Each window has a strict lower and upper time estimate, valid also
in the reflected chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology
open Tube (low high low_pos)
open Projection.Inversion (region plane)

private def line (u : ℝ) : Point 2 := ![u, Real.log (1/2), 0]

private theorem line_continuous : Continuous line := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [line] <;> fun_prop

private theorem core (t : ℝ) : hyper t (line 0) ∈ region := by
  have he : hyper t (line 0) = ![0,1/2,0] := by
    simp [line,hyper,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have hh : ‖plane ![0,1/2,0]‖ = (1:ℝ)/2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [plane_square]
    norm_num
  rw [he]
  change |(0:ℝ)| + ‖plane ![0,1/2,0]‖ < 1
  rw [hh]
  norm_num

private theorem core_nhds :
    ∃ U : Set (Point 2), IsOpen U ∧ line 0 ∈ U ∧
      ∀ x ∈ U, ∀ t ∈ Ioc (0:ℝ) 1, hyper t x ∈ region := by
  let f (p : Point 2 × ℝ) := hyper p.2 p.1
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f,hyper] <;> fun_prop
  have he : {line 0} ×ˢ Icc (0:ℝ) 1 ⊆ f ⁻¹' region := by
    rintro ⟨x,t⟩ ⟨hx,-⟩
    change x = line 0 at hx
    subst x
    exact core t
  obtain ⟨U,V,hu,-,hx,ht,hi⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    ((cone_open 1).preimage hf) he
  exact ⟨U,hu,hx rfl,fun x h t ht' => hi (show (x,t) ∈ U ×ˢ V from
    ⟨h,ht ⟨ht'.1.le,ht'.2⟩⟩)⟩

private theorem high_continuous : Continuous high := by unfold high; fun_prop
private theorem low_continuous : Continuous low := by unfold low; fun_prop

structure Box where
  point : Point 2
  set : Set (Point 2)
  compact : IsCompact set
  near : set ∈ 𝓝 point
  small : set ⊆ domain
  real : ∀ x ∈ set, ∀ t ∈ Ioc (0:ℝ) 1, hyper t x ∈ region

theorem exists_box {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B : Box) (d : ℝ), 0 < d ∧ ∀ x ∈ B.set,
      d < low x ∧ d < low (flip x) ∧ high x < δ ∧ high (flip x) < δ := by
  obtain ⟨U,ho,hp,he⟩ := core_nhds
  let V := U ∩ {x | high x < δ} ∩ {x | high (flip x) < δ}
  have hv : IsOpen V := (ho.inter (isOpen_lt high_continuous continuous_const)).inter
    (isOpen_lt (high_continuous.comp flip_smooth.continuous) continuous_const)
  have h₀ : line 0 ∈ V := by
    refine ⟨⟨hp,?_⟩,?_⟩ <;> simp [high,line,flip,hδ]
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), line t ∈ V ∩ domain := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (line_continuous.continuousAt.preimage_mem_nhds (hv.mem_nhds h₀)),
      Ioo_mem_nhdsGT Real.pi_div_two_pos] with t ht hs
    exact ⟨ht,hs⟩
  obtain ⟨t,ht⟩ := hn.exists
  obtain ⟨d,hd,h₁⟩ := exists_between (lt_min (low_pos ht.2) (low_pos (flip_domain ht.2)))
  let W := V ∩ domain ∩ {x | d < low x} ∩ {x | d < low (flip x)}
  have hw : IsOpen W := ((hv.inter domain_open).inter
    (isOpen_lt continuous_const low_continuous)).inter
    (isOpen_lt continuous_const (low_continuous.comp flip_smooth.continuous))
  obtain ⟨K,hK,hx,hi⟩ := exists_compact_subset hw
    (show line t ∈ W from ⟨⟨ht,(lt_min_iff.mp h₁).1⟩,(lt_min_iff.mp h₁).2⟩)
  refine ⟨⟨line t,K,hK,mem_interior_iff_mem_nhds.mp hx,
    fun _ h => (hi h).1.1.2,fun x h => he x (hi h).1.1.1.1.1⟩,d,hd,fun _ h =>
    ⟨(hi h).1.2,(hi h).2,(hi h).1.1.1.1.2,(hi h).1.1.1.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
