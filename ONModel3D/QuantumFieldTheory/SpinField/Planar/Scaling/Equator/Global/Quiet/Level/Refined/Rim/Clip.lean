module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Strip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Trim
import Mathlib.Tactic.Linarith

/-! Enlarge the central test and shrink the surrounding annulus.
The overlap of the new test with the old condition is kept as an
extra conditioning algebra. -/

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

structure Fits (X F Y : Set ℂ) (d : ℝ) : Prop where
  window : IsOpen (X ∩ F)
  bounded : Bornology.IsBounded F
  test : IsOpen Y
  apart : Disjoint (X ∩ F) Y
  inside : X ∩ F ⊆ above 0
  outer : ball 0 (1/8:ℝ) ⊆ F
  inner : Y ⊆ probe 0 (2*d)
  ring : region 0 (1/8) (2*d) ⊆ X ∩ F

theorem split (w : Seamless M) (ha : IsOpen A) (hb : Bornology.IsBounded A) (hr : 0 < r) :
    M A ≤ join (M (A ∩ ball 0 r)) (M (A \ closedBall 0 r)) := by
  have he : A \ sphere 0 r = A ∩ ball 0 r ∪ A \ closedBall 0 r := by
    ext z
    simp only [mem_union,mem_inter_iff,Set.mem_sdiff,mem_sphere,mem_ball,mem_closedBall,not_le]
    change (z ∈ A ∧ dist z 0 ≠ r) ↔ _
    rw [ne_iff_lt_or_gt]
    tauto
  conv_lhs => rw [(Cell.circle w 0 hr).remove ha hb,he]
  exact w.union_le (ha.inter isOpen_ball) (ha.sdiff isClosed_closedBall)
    (hb.subset inter_subset_left) (hb.subset sdiff_subset)

theorem Fits.compare [TopologicalSpace.SeparableSpace H] (h : Fits X F Y d)
    (w : Seamless M) (hΩ : ‖Ω‖ = 1) (k : Band d r t) :
    frameCharge Ω M X F Y ≤ frameCharge Ω M (base 0 t) (ball 0 r) (probe 0 t) := by
  let P := X ∩ F
  let D := region 0 r t
  let J := (M (ball 0 r)).commutant
  let Z := probe 0 t
  let T := P ∩ ball (0:ℂ) t
  have hb : Bornology.IsBounded P := h.bounded.subset inter_subset_right
  have hi : D ⊆ P := fun _ hz => h.ring
    ⟨⟨hz.1.1,fun ht => hz.1.2 (closedBall_subset_closedBall k.inner.le ht)⟩,
      ball_subset_ball k.right.le hz.2⟩
  have hf : ball (0:ℂ) r ⊆ F := (ball_subset_ball k.right.le).trans h.outer
  have ht : Z ⊆ ball 0 r := inter_subset_right.trans
    (ball_subset_ball (by linarith only [k.gap,k.hole]))
  have hj : T ⊆ Z := fun _ hz => ⟨h.inside hz.1,hz.2⟩
  have hy : Y ⊆ Z := h.inner.trans (inter_subset_inter_right _
    (ball_subset_ball k.inner.le))
  have hd : Apart (join (M D) J) (M Z) :=
    Apart.join_left (w.planar.locality (disjoint_left.mpr fun _ hz hz' =>
      hz.1.2 (ball_subset_closedBall hz'.2))) (anti (w.planar.isotone ht))
  have hg : M P ≤ join (join (M D) J) (M T) := by
    refine (split w h.window hb k.radius).trans (join_le.mpr ⟨?_,?_⟩)
    · refine (split w (h.window.inter isOpen_ball) (hb.subset inter_subset_left) k.hole).trans
        (join_le.mpr ⟨?_,?_⟩)
      · have hpt : P ∩ ball 0 r ∩ ball 0 t ⊆ T := fun _ hz => ⟨hz.1.1,hz.2⟩
        exact (w.planar.isotone hpt).trans (le_join_right ..)
      have he : (P ∩ ball 0 r) \ closedBall 0 t ⊆ D :=
        fun _ hz => ⟨⟨h.inside hz.1.1,hz.2⟩,hz.1.2⟩
      exact (w.planar.isotone he).trans ((le_join_left ..).trans (le_join_left ..))
    have he : M (P \ closedBall 0 r) ≤ J :=
      w.planar.locality (disjoint_left.mpr fun _ hz hu => hz.2 (ball_subset_closedBall hu))
    exact he.trans ((le_join_right ..).trans (le_join_left ..))
  have hl := (anti (w.planar.isotone hf)).trans ((le_join_right (M D) J).trans
    (le_join_left _ (M T)))
  exact Corner.Thin.conditioned (UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ)
    (w.planar.matrix T (h.window.inter isOpen_ball) (hb.subset inter_subset_left))
    (w.planar.matrix Y h.test (isBounded_ball.subset (hy.trans ht))) hd
    (w.planar.locality h.apart) (w.planar.isotone hj) (w.planar.isotone hy)
    (join_le.mpr ⟨w.planar.isotone hi,w.planar.isotone inter_subset_left⟩)
    (join_le.mpr ⟨hg,hl⟩)

theorem Fits.bound [TopologicalSpace.SeparableSpace H] (h : Fits X F Y d)
    (q : Lower.Source G τ V) (hg : Corner.Circles G) (hd : 0 < d) (hs : d < 1/1024) :
    frameCharge G.vacuum (planeNet G.net) X F Y ≤ Corner.Thin.fee G (1/128) (1/64) (3*d) := by
  obtain ⟨r,t,k,he⟩ := centered_fee q hg hd hs
  exact (h.compare ⟨q.planar,q.circles⟩ q.unit k).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
