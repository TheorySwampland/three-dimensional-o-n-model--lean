module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Tip

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Move
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A transverse pair costs a bounded amount at every scale.
For a large frame use an exact intermediate circle to put the entire
exterior in the far measurement, then use the two endpoint displays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar

open Metric Set MeasureTheory Filter
open Loop.Time
open Strong.Hinge (outside_disjoint)
open Strong.Opening (inset inset_open exterior exterior_open
  estimate_uniform open_matrix union_net frameCharge)
open Strong.Taper (soften_lower soften_upper)
open Refined.Cell (Seam)
open Strong.Edge (Measures)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {N Y : Set ℂ} {c z : ℂ} {b d s C r ε : ℝ} {g : Pair N c d}
    {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

namespace Wide

variable (h : Wide g b)
include h

theorem gate (hr : 7*d/8 < r) (ho : IsOpen Y) (hy : Y ⊆ closedBall c (d/4)) :
    Gate (inset (retained g b) 0) (N ∩ ball c r) ((N ∩ ball c r) ∪ Y)
      (exterior (ball c r)) (cut g b) b := by
  have hY (z : ℂ) (hz : z ∈ Y) : cut g b z < -(120*b) := by
    apply soften_upper h.pos
    unfold offset
    linarith only [mem_closedBall.mp (hy hz),g.cross.mid.1,h.large,h.pos]
  refine ⟨?_,(g.opened.inter isOpen_ball).union ho,exterior_open _,
    (outside_disjoint _).symm.mono_left inter_subset_right,?_,?_,?_⟩
  · intro z hz
    rw [retained_zero] at hz
    have hp : 0 < 300000*b - |offset g z| := hz.2
    have hh := le_abs_self (offset g z)
    unfold offset at hp hh
    exact ⟨hz.1.1,mem_ball.mpr (by linarith only [hr,hp,hh,g.cross.mid.2,h.large,h.pos])⟩
  · intro z hz
    have hh : r ≤ dist z c := le_of_not_gt fun h' => hz (subset_closure (mem_ball.mpr h'))
    apply soften_lower h.pos
    unfold offset
    linarith only [hr,hh,g.cross.mid.2,h.large,h.pos]
  · intro z hz hx
    exact hz.resolve_right fun hy' => by linarith only [hY z hy',hx,h.pos]
  intro z hz hx
  have hn := hz.resolve_right fun hy' => (hY z hy').not_ge (abs_le.mp hx).1
  obtain ⟨ha,hb⟩ := h.window hx
  rw [retained_zero]
  exact ⟨⟨hn.1,mem_ball.mpr hb⟩,ha⟩

end Wide

variable [TopologicalSpace.SeparableSpace H]

theorem dual_ball (q : Lower.Source G τ V) (c : ℂ) (hd : 0 < d) :
    ∃ r ∈ Ioo (7*d/8) d, (𝓜 (ball c r)).commutant = 𝓜 (exterior (ball c r)) := by
  have ht := Refined.Dual.countable_exception q (I := Ioo (7*d/8) d) (D := ball c)
    (fun _ _ => isBounded_ball) (fun _ _ => isOpen_ball)
    (fun _ hr => ⟨c,mem_ball_self (lt_trans (by positivity) hr.1)⟩)
    (fun _ _ _ _ h => closure_ball_subset_closedBall.trans (closedBall_subset_ball h))
  by_contra h
  have hi : (Ioo (7*d/8) d).Countable := by
    apply ht.mono
    intro r hr
    refine ⟨hr,fun he => h ⟨r,hr,?_⟩⟩
    rw [← he,VonNeumannAlgebra.commutant_commutant]
    rfl
  have hz := hi.measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (by linarith only [hd] : 0 < d-7*d/8)).ne' hz

theorem Wide.bound (h : Wide g b) (q : Lower.Source G τ V) (v : Vacuum x)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (hn : Seam 𝓜 (frontier N)) (hε : 0 ≤ ε) (he : Strong.Estimates x 𝓜 48 b ε)
    (hC : 0 ≤ C) (hp : Measures x 𝓜 (10^14) b (1/100000) 2 C)
    (ho : IsOpen Y) (hy : Y ⊆ closedBall c (d/4)) (hd : Disjoint N Y) :
    frameCharge x 𝓜 N (ball c d) Y ≤ ENNReal.ofReal (3*ε+2*C) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  obtain ⟨r,hr,hr'⟩ := dual_ball q c g.size
  have hs : 0 < r := by linarith only [hr.1,g.size]
  have hi : Y ⊆ ball c r := hy.trans (closedBall_subset_ball (by linarith only [hr.1,g.size]))
  refine (Strong.Hinge.narrow_frame m v.unit g.opened isOpen_ball isOpen_ball
    (Refined.Cell.disk m _ hs) (ball_subset_ball hr.2.le) hd hi).trans ?_
  rw [frameCharge,hr',ENNReal.ofReal_add (by positivity : 0 ≤ 3*ε) (by positivity : 0 ≤ 2*C)]
  have hx := open_matrix m.planar (planeNet_openLimit _) (exterior_open (ball c r))
  have hd' := outside_disjoint (ball c r)
  refine (FiniteChain.info_le v.finite v.unit (adjoins x) hx
    (q.planar.locality (hd'.mono_right inter_subset_right)) (q.planar.locality (hd'.mono_right hi))
    (q.planar.locality (hd.mono_left inter_subset_left))).trans ?_
  rw [← union_net m (g.opened.inter isOpen_ball) ho]
  have cc := h.chart m
  let D := inset (retained g b) 0
  have hu (z : ℂ) (hz : z ∈ exterior D) : retained g b z ≤ 0 :=
    le_of_not_gt fun hh => hz (subset_closure hh)
  refine ((h.gate hr.1 ho hy).compare m v (inset_open cc.depth.continuous 0)
    (frontier_rim g m hn b) h.pos cc.cut.continuous).trans ?_
  refine estimate_uniform (ι := ↥g.cross.points) cc q v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) he hc
    hε (Strong.Opening.east_open (exterior_open _) cc.cut.continuous)
    (fun z hz => ⟨hu z hz.1,hz.2⟩) (fun z hz => ⟨hu z hz.1,hz.2⟩) ?_
  intro s hs'
  let a := g.place hs'.1.le (by linarith only [hs'.2,h.large,h.pos])
  exact ⟨frame a b,view a b,h.endpoints a hs' m,h.cost a hs' hC hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar
end
