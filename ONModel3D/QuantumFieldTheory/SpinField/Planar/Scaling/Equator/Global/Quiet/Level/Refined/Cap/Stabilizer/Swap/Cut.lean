module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Fixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose an annulus invariant under inversion in the target circle. The strict nesting gives the necessary exactness off a countable set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Loop.Time
open Refined.Cell (Dilates InteriorExact ExteriorExact chartRadius envelope)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {c : ℂ} {R b i o u s : ℝ}

local notation "P" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

theorem inner (hb : 0 < b) (ho : b < o) : b^2/o < b := by
  rw [div_lt_iff₀ (hb.trans ho),sq]
  exact mul_lt_mul_of_pos_left ho hb

theorem anti (hb : 0 < b) : StrictAntiOn (fun x : ℝ => b^2/x) (Ioi b) :=
  fun _ hx _ _ h => div_lt_div_of_pos_left (sq_pos_of_pos hb) (hb.trans hx) h

variable [TopologicalSpace.SeparableSpace H]

theorem annulus (q : Lower.Source G τ V) (hb : 0 < b) (c : ℂ) (R : ℝ) :
    {o ∈ Ioo b (R-dist c 0) |
      ¬ExteriorExact P (ball 0 R) (Window.ring c (b^2/o) o)}.Countable := by
  let D (o : ℝ) := Window.ring c (b^2/o) o
  have hi (o : ℝ) (ho : b < o) : 0 < b^2/o := div_pos (sq_pos_of_pos hb) (hb.trans ho)
  have he := Dual.countable_exception (D := D) (I := Ioi b) q
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure)
    (fun o ho => Radius.room (hi o ho) (by
      rw [dist_self,add_zero]
      exact (inner hb ho).trans ho))
    (fun i hi o ho h => Radius.strict_difference isOpen_ball
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball h))
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (anti hb hi ho h))))
  refine he.mono ?_
  rintro o ⟨ho,h⟩
  have m : Seamless P := ⟨q.planar,q.circles⟩
  have hR : 0 < R := by linarith only [ho.1,ho.2,hb,dist_nonneg (x := c) (y := 0)]
  refine ⟨ho.1,fun hl => h (Cell.exterior_exact m isOpen_ball (Cell.disk m 0 hR) ?_ hl)⟩
  exact fun z hz => mem_ball.mpr (by linarith only [mem_ball.mp hz.1,ho.2,dist_triangle z c 0])

theorem selected (q : Lower.Source G τ V) (hd : Dilates G) (hb : 0 < b)
    (hm : (1001/1000)*b + dist c 0 < R) :
    ∃ o ∈ Ioo b (1001/1000*b), Radius.Selected P 0 c R b (b^2/o) o := by
  have he := (Radius.inside q hd 0 c R).union (Radius.inside q hd c c b)
  let D := {o ∈ Ioi b | b^2/o ∈ {i ∈ Ioo 0 (R-dist c 0) |
    ¬InteriorExact P (ball 0 R) (ball c i)} ∪ {i ∈ Ioo 0 (b-dist c c) |
    ¬InteriorExact P (ball c b) (ball c i)}}
  have hc : D.Countable :=
    (show MapsTo (fun o => b^2/o) D _ from fun _ h => h.2).countable_of_injOn
      ((anti hb).injOn.mono fun _ h => h.1) he
  have hx := (Radius.outside_disk q 0 c R).union
    ((Radius.outside_ring q hd 0 c R hb).union (annulus q hb c R))
  obtain ⟨o,ho,ho₁,ho₂⟩ :=
    ((hc.union hx).dense_compl ℝ).exists_between (show b < 1001/1000*b by linarith only [hb])
  have hv : o ∉ D := fun h => ho (.inl h)
  have hh : o < R-dist c 0 := by linarith only [hm,ho₂]
  have hi := inner hb ho₁
  have hp := hb.trans ho₁
  have hI : 0 < b^2/o := by positivity
  refine ⟨o,⟨ho₁,ho₂⟩,hI,hi,ho₁,by linarith only [hh],?_,?_,?_,?_,?_⟩
  · exact by_contra fun h => hv ⟨ho₁,.inl ⟨⟨hI,hi.trans (ho₁.trans hh)⟩,h⟩⟩
  · exact by_contra fun h => ho (.inr (.inl ⟨⟨hp,hh⟩,h⟩))
  · exact by_contra fun h => hv ⟨ho₁,.inr ⟨⟨hI,by rwa [dist_self,sub_zero]⟩,h⟩⟩
  · exact by_contra fun h => ho (.inr (.inr (.inl ⟨⟨ho₁,hh⟩,h⟩)))
  exact by_contra fun h => ho (.inr (.inr (.inr ⟨⟨ho₁,hh⟩,h⟩)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
