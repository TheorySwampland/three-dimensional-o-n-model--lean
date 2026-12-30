module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Slide
import Mathlib.Tactic.Linarith

/-! Transfer a local aperture estimate with both reference boxes bounded.
The lower reading may use any open enlargement of the measured lower
box. The observed upper exterior is exhausted through bounded windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set Real Filter MeasureTheory Metric
open StatisticalMechanics
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Lower
open Arm.Slot.Step.Jump
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Isolated
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D W' D' w h K : ℝ}
    {X Y B C : Set ℂ}

theorem box_bounded (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hp : Pairs Ω M t V) (he : Enlargement Ω M t V)
    (hw : w ≤ W) (hh : h ≤ D)
    (hk : ∀ᶠ N : ℝ in atTop, Flat.one (Plane.entropy ν) (N*W) (N*D) (N*w) (N*h) ≤ K)
    (hx : IsOpen X) (hX : Sweep.Window X) (hy : IsOpen Y) (hY : Sweep.Window Y)
    (hb : IsOpen B) (hB : Sweep.Window B) (hc : IsOpen C) (hC : Sweep.Window C)
    (hi : X ⊆ Flat.bar w h) (hd : Disjoint B (Flat.top W D))
    (hgap : Disjoint (closure X) (closure B)) (hxy : closure X ⊆ Y)
    (hj : closure (Flat.bottom W D) ⊆ C) (hs : Disjoint (closure Y) (closure C)) :
    mutualInfo Ω (M X) (M B) - mutualInfo Ω (M Y) (M C) ≤ K := by
  by_contra! hn
  let δ := (mutualInfo Ω (M X) (M B) - mutualInfo Ω (M Y) (M C) - K)/4
  have hδ : 0 < δ := by unfold δ; linarith only [hn]
  obtain ⟨ω,hω,hk'⟩ := Room.sample hν ht hw hh hk hδ
  have h₁ := (hp ω hω hx hX hb hB hgap).lower (Light.Patch.positive _ _)
    (Light.Patch.normalized _ _) (hp.finite hV ht hΩ hx hX hb hB hgap) (sub_lt_self _ hδ)
  have h₂ := he.upper hp hV ht hΩ hω hX (Flat.window_bottom ..)
    hy hY hc hC hxy hj hs (lt_add_of_pos_right _ hδ)
  obtain ⟨p,hu,hv,hk₀⟩ := (h₁.and (h₂.and ((hk' hX hi hB hd).filter_mono hV))).exists
  change mutualInfo Ω (M X) (M B) - δ <
    Light.Patch.cost (Contact.test t ω X) (Contact.test t ω B) p at hu
  unfold δ at hu hv hk₀
  linarith only [hn,hu,hv,hk₀]

theorem box_far [TopologicalSpace.SeparableSpace H] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hp : Pairs Ω (planeNet N) t V)
    (he : Enlargement Ω (planeNet N) t V)
    (hw : w ≤ W) (hh : h ≤ D) (hW : 0 < W) (hD : 0 < D)
    (hk : ∀ᶠ r : ℝ in atTop, Flat.one (Plane.entropy ν) (r*W) (r*D) (r*w) (r*h) ≤ K)
    (hx : IsOpen X) (hX : Sweep.Window X) (hy : IsOpen Y) (hY : Sweep.Window Y)
    (hc : IsOpen C) (hC : Sweep.Window C)
    (hi : X ⊆ Flat.bar w h) (hxy : closure X ⊆ Y)
    (hsub : closure X ⊆ rectangle (-W) W D) (hj : closure (Flat.bottom W D) ⊆ C)
    (hs : Disjoint (closure Y) (closure C)) :
    mutualInfo Ω (planeNet N X) (planeNet N (closure (rectangle (-W) W D))ᶜ) -
      mutualInfo Ω (planeNet N Y) (planeNet N C) ≤ K := by
  let P := rectangle (-W) W D
  let E := (closure P)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hdis : Disjoint (closure X) (closure E) :=
    disjoint_compl_right.mono hsub (closure_minimal (compl_subset_compl.mpr subset_closure)
      (show IsOpen P from open_rectangle _ _ _).isClosed_compl)
  have hfin := hp.unbounded hV ht hΩ hm hx hX hE hdis
  let F : ℕ → Set ℂ := fun n => E ∩ ball 0 n
  have hF : Monotone F :=
    fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr h))
  have ho (n : ℕ) : IsOpen (F n) := hE.inter isOpen_ball
  have hu : ⋃ n, F n = E := by simp only [F,← inter_iUnion, iUnion_ball_nat,inter_univ]
  have hi' := (planeNet_openLimit N).inner hm.isotone hF ho hu Ω
  apply le_of_tendsto' ((hfin.tendsto_inner hΩ hi').sub_const _)
  intro n
  exact box_bounded hν ht hV hΩ hp he hw hh hk hx hX hy hY (ho n)
    ⟨(ho n).measurableSet, isBounded_ball.subset inter_subset_right⟩ hc hC hi
    (disjoint_compl_left.mono inter_subset_left (Room.top_closure hW hD))
    (hdis.mono_right (closure_mono inter_subset_left)) hxy hj hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
