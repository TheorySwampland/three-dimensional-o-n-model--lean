module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Clip
import Mathlib.Tactic.Linarith

/-! Map the disk or its exterior to the upper half-plane, normalize
the frame radius, and compare the original cap with the exact
half-annulus selected for this thickness ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim

open Set Metric Filter MeasureTheory Real
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Geometry.Pulse (above below)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (frameCharge)
open scoped ENNReal Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {X Y N A B F : Set ℂ} {b c p z : ℂ} {s r t d R : ℝ}

open Complex (I)
open Corner.Chart (flatten flatten_apply flatten_twice flatten_pole flatten_disk flatten_height
  open_flatten dist_flatten placePlane placePlane_map)
variable {u : Circle}

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion

theorem flat_transport (hg : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hx : IsOpen X) (hf : IsOpen F) (hy : IsOpen Y)
    (hl : -I ∉ F) (hn : -I ∉ Y) :
    frameCharge G.vacuum (planeNet G.net) X F Y =
      frameCharge G.vacuum (planeNet G.net)
        (flatten ⁻¹' X) (flatten ⁻¹' F) (flatten ⁻¹' Y) := by
  obtain ⟨m,hm⟩ := hg (-I) (Real.sqrt 2) (Real.sqrt_pos.mpr two_pos)
  have hv : (mirror m).act G.vacuum = G.vacuum := modularConjugation_vacuum m.1 m.2
  have hi {A : Set ℂ} (ho : IsOpen A) (ha : -I ∉ A) :
      (mirror m).image (planeNet G.net A) = planeNet G.net (flatten ⁻¹' A) :=
    (hm _ ho ha).trans (congrArg _ (Corner.Chart.image_flatten A))
  rw [frameCharge,frameCharge,← preimage_inter,← (mirror m).charge_eq hΩ,hv,
    (mirror m).image_join,(mirror m).image_commutant,hi (hx.inter hf) (fun h => hl h.2),
    hi hf hl,hi hy hn]

theorem inside_unit (hs : 0 < s) (hr : s ≤ 1) (u : Circle) {z : ℂ}
    (h : flatten (placePlane s u z) ∈ ball I s) :
    s * ‖z‖ ≤ dist (flatten (placePlane s u z)) I := by
  rw [← place_norm u hs]
  exact flat_lower hr h

theorem flat_fit (hs : 0 < s) (hr : s ≤ 1) (hd : 0 < d) (he : d < 1/1024)
    (ho : IsOpen N) (hp : -I ∉ N) (h : Oriented N s u) :
    Fits (placePlane s u ⁻¹' (flatten ⁻¹' (N \ closedBall I (s*d))))
      (placePlane s u ⁻¹' (flatten ⁻¹' ball I s))
      (placePlane s u ⁻¹' (flatten ⁻¹' (N ∩ ball I (s*d)))) d := by
  have hc := Corner.Chart.continuous_placePlane s u
  have hx := open_flatten (ho.sdiff (isClosed_closedBall (x := I) (ε := s*d))) (fun h => hp h.1)
  have hf := open_flatten (isOpen_ball (x := I) (ε := s)) (pole_miss hr)
  have hy := open_flatten (ho.inter (isOpen_ball (x := I) (ε := s*d))) (fun h => hp h.1)
  refine ⟨(hx.preimage hc).inter (hf.preimage hc),?_,hy.preimage hc,?_,?_,?_,?_,?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨1,fun z hz => ?_⟩
    have hi := inside_unit hs hr u (z := z) hz
    exact (mul_le_mul_iff_right₀ hs).mp
      ((hi.trans (mem_ball.mp hz).le).trans_eq (mul_one s).symm)
  · exact disjoint_left.mpr fun _ hz hz' => hz.1.2 (ball_subset_closedBall hz'.2)
  · exact fun z hz => (h z (point_miss hr hz.2)).mp hz.1.1
  · exact fun _ hz => flat_inside u hs hr hz
  · intro z hz
    have ht : flatten (placePlane s u z) ∈ ball I s :=
      ball_subset_ball (mul_le_of_le_one_right hs.le (by linarith only [he])) hz.2
    have hi := (inside_unit hs hr u ht).trans_lt (mem_ball.mp hz.2)
    refine ⟨(h z (point_miss hr ht)).mp hz.1,mem_ball_zero_iff.mpr ?_⟩
    linarith only [(mul_lt_mul_iff_right₀ hs).mp hi,hd]
  · intro z hz
    have ht := flat_inside u hs hr hz.2
    refine ⟨⟨(h z (point_miss hr ht)).mpr hz.1.1,?_⟩,ht⟩
    intro hl
    have hi := (inside_unit hs hr u ht).trans (mem_closedBall.mp hl)
    exact hz.1.2 (mem_closedBall_zero_iff.mpr
      (by linarith only [(mul_le_mul_iff_right₀ hs).mp hi,hd]))

theorem unit_bound [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hg : Corner.Circles G) (hm : Cell.Dilates G) (hs : 0 < s) (hr : s ≤ 1)
    (hd : 0 < d) (he : d < 1/1024) (h : N = ball 0 1 ∨ N = (closedBall 0 1)ᶜ) :
    frameCharge G.vacuum (planeNet G.net) (N \ closedBall I (s*d)) (ball I s)
      (N ∩ ball I (s*d)) ≤ Corner.Thin.fee G (1/128) (1/64) (3*d) := by
  obtain ⟨u,hu⟩ := oriented hs h
  have ho : IsOpen N := h.elim (fun e => e.symm ▸ isOpen_ball)
    (fun e => e.symm ▸ isClosed_closedBall.isOpen_compl)
  have hp : -I ∉ N := by rcases h with rfl|rfl <;> simp
  let X := N \ closedBall I (s*d)
  let Y := N ∩ ball I (s*d)
  have hx : IsOpen X := ho.sdiff isClosed_closedBall
  have hy : IsOpen Y := ho.inter isOpen_ball
  have hb : Bornology.IsBounded (flatten ⁻¹' Y) := (flat_bounded hr).subset
    (preimage_mono (inter_subset_right.trans (ball_subset_ball
      (mul_le_of_le_one_right hs.le (by linarith only [he])))))
  rw [flat_transport hg q.unit hx isOpen_ball hy (pole_miss hr) (fun hn => hp hn.1),
    transform (placePlane_map hs q.rigid (hm s hs) u) q.unit
      (open_flatten hx (fun hn => hp hn.1)) (open_flatten isOpen_ball (pole_miss hr))
      (flat_bounded hr) (open_flatten hy (fun hn => hp hn.1)) hb]
  exact (flat_fit hs hr hd he ho hp hu).bound q hg hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
