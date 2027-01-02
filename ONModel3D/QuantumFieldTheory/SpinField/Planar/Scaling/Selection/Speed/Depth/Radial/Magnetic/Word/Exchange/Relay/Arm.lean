module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
import Mathlib.Tactic.Positivity

/-! At the shorter intermediate scales each arm separately retains a bounded signed projection. This requires only room for its annulus, even when the diameter has merely polynomial growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample)
open Exchange.Station (Point Distance centered Offset)
open Exchange.Projection (Bounds Projected)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {a b : Signal.Mark} {i : Fin 2}
    {q : Bounds k} {u v : Direction}
local notation "S" => box (extentBox m j)

open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Expense (Input Colored)
open Exchange.Station (direct parent parent_color)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {L : ℕ} {ε Z D H : ℝ} {w : Expense.Price ν m ε}

set_option maxHeartbeats 2000000 in
theorem arm (z : Location m j d a b) (hc : Meet.Mixing.Interior K)
    (ha : Expense.Stage w hc β j k L q.r (exp (-(D+10)*j)) Q)
    (hl : w.Late j Z) (hm : Expense.Marked β mark)
    (hZ : 0 ≤ Z) (hz : ∀ i z, |mark i z| ≤ Z)
    (hf : Projection.Factor ν q L d j ε Z D H u)
    (hf' : Projection.Factor ν q L d j ε Z D H v) (i : Fin 2) :
    ∃ f g, Projection.Arm Q (z.place.read hc) (Layout.outer m j d b.1 : Set Site)
      k q.r q.s q.M q.B q.η q.E
      (report (pointKernel A ⟨b.1,z.place.point⟩) (Lift.read mark v i)) f ∧
      Projection.Arm Q (z.place.read hc) (Layout.outer m j d b.1 : Set Site)
        k q.r q.s q.M q.B q.η q.E
        (report (sample K (0,{a.1}) (z.actual hc).letter.within)
          (Lift.at_site a.1 (Lift.read mark u i))) g := by
  let x : ↥S := ⟨b.1,z.place.point⟩
  let t := z.actual hc
  have h₀ : ‖x.val-b.1‖ ≤ 4*(width m:ℝ) := by
    change ‖b.1-b.1‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  have hp := Input.point hc β (y := x) h₀
  have hv := Input.local_report hc ha.respects t.letter
  have hc₀ : Colored (fun g => β g) k (direct mark) := hm.source k
  have hx (i y) : testNorm k q.r (direct mark i y) ≤ Z := by
    rw [direct,testNorm,radius_C,realNorm_eq]
    exact hz i y
  have hy (i y) : testNorm k q.r (parent mark t.parent i y) ≤ Z :=
    hx i (y ⟨t.parent,mem_singleton_self _⟩)
  obtain ⟨f,hf₀⟩ := Wedge.family ha hl hp hc₀ hZ hx
  obtain ⟨g,hg₀⟩ := Wedge.family ha hl hv (parent_color hm t.parent k) hZ hy
  have ht : (pointKernel A x).Uses t.large :=
    (Expense.point_uses A _).mono (Set.singleton_subset_iff.mpr (Position.narrow (z.place.offset h₀)))
  have ht' : t.row.Uses t.large :=
    t.letter.uses.mono (fun _ h => Position.narrow (t.position.offset h))
  have hG : 0 ≤ Wedge.scale ν L d j ε := by
    rw [Wedge.scale,mul_div_assoc]
    exact mul_nonneg (exp_pos _).le (Wedge.unit_pos w.growth _ _).le
  exact ⟨_,_,Projection.arm (hf₀.forecast z.place) (exp_pos _).le ht hZ hG hx
    q.small q.order hf'.raw hf'.scaled q.room hf'.transfer q.self i,
    Projection.arm (hg₀.forecast z.place) (exp_pos _).le ht' hZ hG hy
      q.small q.order hf.raw hf.scaled q.room hf.transfer q.self i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
