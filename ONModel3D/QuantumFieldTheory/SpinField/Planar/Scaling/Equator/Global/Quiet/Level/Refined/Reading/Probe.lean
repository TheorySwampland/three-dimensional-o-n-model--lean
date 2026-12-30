module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Envelope
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! Ordinary information at the two poles and at the exterior of
the chart. A slightly smaller disk with exact duality suffices as
the comparison region for a separated exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (magnify PlanarLocal)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time Filter
open Physical (north south hull core arc thickness)
open Refined.Cell (envelope chartRadius)
open scoped Pointwise

variable {x Ω : H} {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {κ R s ε : ℝ} {z : ℝ × ℝ}

theorem vacuum_gap (hΩ : ‖Ω‖ = 1) (h : ExteriorFinite Ω M) (hm : PlanarLocal M)
    (ha : IsOpen A) (hn : A.Nonempty) (hg : Strong.Gap 48 (1/200) A B) :
    FiniteInfo Ω (M A) (M B) := by
  have hl : closure A ⊆ (closure B)ᶜ := by
    intro w hw hw'
    obtain ⟨u,hu,he⟩ := Metric.mem_closure_iff.mp hw (1/300) (by norm_num)
    obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hw' (1/300) (by norm_num)
    linarith only [hg.far u hu v hv,he,hd,dist_triangle_left u v w,dist_comm w u,dist_comm w v]
  have hb := isBounded_iff_forall_norm_le.mpr ⟨48,hg.near⟩
  have hf := h A (closure B)ᶜ ha hb isClosed_closure.isOpen_compl
    (hn.mono (subset_closure.trans hl)) hl
  exact hf.mono hΩ le_rfl (hm.locality (disjoint_compl_right.mono_left subset_closure))

variable [TopologicalSpace.SeparableSpace H]

theorem disk_info (q : Lower.Source G τ V)
    (hx : ‖x‖ = 1) (h : Strong.Estimates x (planeNet G.net) 48 (1/200) ε)
    (hr : 0 < r) (hu : r ≤ 48) (hd : r + 1/100 < R) :
    FiniteInfo x (planeNet G.net (ball 0 r)) (planeNet G.net (ball 0 R)).commutant := by
  have hc := Dual.countable_exception (D := fun t => ball 0 t) (I := Ioi (0:ℝ)) q
    (fun _ _ => isBounded_ball) (fun _ _ => isOpen_ball) (fun _ h => ⟨0,mem_ball_self h⟩)
    (fun _ _ _ _ h => closure_ball_subset_closedBall.trans (closedBall_subset_ball h))
  obtain ⟨s,hs,hl,hh⟩ := (hc.dense_compl ℝ).exists_between hd
  have he : (planeNet G.net (closure (ball 0 s))ᶜ).commutant = planeNet G.net (ball 0 s) :=
    by_contra fun h => hs ⟨by exact (show 0 < s by linarith only [hr,hl]),h⟩
  have hg : Strong.Gap 48 (1/200) (ball 0 r) (closure (ball 0 s))ᶜ := by
    refine ⟨fun _ hz => (mem_ball_zero_iff.mp hz).le.trans hu,?_⟩
    intro u hv v hw
    have hv' := mem_ball.mp hv
    have hw' : s ≤ dist v 0 := le_of_not_gt fun h => hw (subset_closure (mem_ball.mpr h))
    linarith only [hl,hv',hw',dist_triangle v u 0,dist_comm u v]
  have hi := (h.gap hx q.planar (by norm_num) isOpen_ball isClosed_closure.isOpen_compl hg).1
  apply hi.mono hx le_rfl
  rw [← VonNeumannAlgebra.commutant_commutant (planeNet G.net (closure (ball 0 s))ᶜ),he]
  exact anti (q.planar.isotone (ball_subset_ball hh.le))

theorem placed_info (q : Lower.Source G τ V) (hf : ExteriorFinite G.vacuum (planeNet G.net))
    (hx : ‖x‖ = 1) (h : Strong.Estimates x (planeNet G.net) 48 (1/200) ε)
    (hz : z ∈ Loop.patch) (hr : 0 < r) (hu : r ≤ 2) (hd : r + 1/4 < R) :
    let N := Table.net G z
    FiniteInfo x (N (ball 0 r)) (N (ball 0 R)).commutant ∧
    FiniteInfo G.vacuum (N (ball 0 r)) (N (ball 0 R)).commutant := by
  have hs := orbit_pos hz
  obtain ⟨hl,hh⟩ := Strong.orbit_bounds hz
  have hu' : orbit z * r ≤ 48 :=
    (mul_le_mul hh hu hr.le (by norm_num)).trans (by norm_num)
  have hd' : orbit z * r + 1/100 < orbit z * R := by
    linarith only [mul_lt_mul_of_pos_left hd hs,hl]
  have he : orbit z * r < orbit z * R := by linarith only [hd']
  have hp := mul_pos hs hr
  have hm (a : ℝ) : Table.net G z (ball 0 a) = planeNet G.net (ball 0 (orbit z*a)) := by
    change planeNet G.net (orbit z • ball (0:ℂ) a) = _
    rw [smul_ball hs.ne',smul_zero,Real.norm_of_nonneg hs.le]
  dsimp only
  rw [hm,hm]
  exact ⟨disk_info q hx h hp hu' hd',hf _ _ isOpen_ball isBounded_ball isOpen_ball
    ⟨0,mem_ball_self (hp.trans he)⟩ (closure_ball_subset_closedBall.trans (closedBall_subset_ball he))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
