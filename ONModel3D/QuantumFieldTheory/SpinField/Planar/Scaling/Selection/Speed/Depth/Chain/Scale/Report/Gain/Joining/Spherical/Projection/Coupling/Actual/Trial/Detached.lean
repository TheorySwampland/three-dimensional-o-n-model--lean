module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Allow a different legal support for every exterior leg. A row retained
on every support can be tested simultaneously at all of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)

open Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Finset

variable {κ : Type} {F : Frame κ} {M : Model F}
    {n : ℕ} {i : Fin (Atlas.count n)} {x : Atlas.Space}
    {d : Item × Atlas.Space → Set Atlas.Space} {r : Item × Atlas.Space → ℝ}

variable {v w u : Graph} {S T : Finset (Cell n)}
local notation "σ₀" => (1/(n:ℝ))

local notation "R₀" => (M.radius*σ₀)
variable {p : Cell n}
set_option maxHeartbeats 1600000

def abroad (M : Model F) (n : ℕ) (u : Graph) (j : Fin u.word.1) : Finset (Cell n) :=
  univ.filter fun q : Cell n => 2*(M.radius*(1/(n:ℝ))) + M.guard*u.finalScale F.ratio.val j <
    dist q.center (u.point j)

def Detached (M : Model F) (p : Cell n) (v u : Graph) : Prop :=
  ∀ j : Fin u.word.1, p ∈ abroad M n u j ∧ M.Valid Cell.center (1/(n:ℝ)) (abroad M n u j) v

theorem mem_abroad {j : Fin u.word.1} :
    p ∈ abroad M n u j ↔ 2*R₀ + M.guard*u.finalScale F.ratio.val j <
      dist p.center (u.point j) := by
  simp only [abroad,mem_filter,mem_univ,true_and]

theorem Detached.bound (h : Detached M p v u) (j : Fin u.word.1) :
    2*R₀ + M.guard*u.finalScale F.ratio.val j < dist p.center (u.point j) :=
  mem_abroad.mp (h j).1

theorem detached_of_apart {ha : 0 ≤ 3*M.radius}
    (hv : M.Valid Cell.center σ₀ S v) (hu : M.Valid Cell.center σ₀ T u)
    (hs : (Pressure.Geometry.contact n (3*M.radius) ha).Apart (insert p S) T) :
    Detached M p v u := by
  intro j
  obtain ⟨y,hy,h₁⟩ := hu.2.2.2.2 j
  have he (q : Cell n) (hq : q ∈ insert p S) : q ∈ abroad M n u j := by
    have hd : 3*R₀ < dist q.center y.center := by
      rw [show 3*R₀ = 3*M.radius/(n:ℝ) by ring]
      exact lt_of_not_ge (hs q hq y hy)
    rw [mem_abroad]
    linarith only [h₁,hd,dist_triangle q.center (u.point j) y.center]
  refine ⟨he _ (mem_insert_self ..),hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,?_⟩
  intro i
  obtain ⟨x,hx,h₂⟩ := hv.2.2.2.2 i
  exact ⟨x,he _ (mem_insert_of_mem hx),h₂⟩

theorem Detached.separate (h : Detached M p v u) (i : Fin v.word.1) (j : Fin u.word.1) :
    R₀ + M.guard*v.finalScale F.ratio.val i + M.guard*u.finalScale F.ratio.val j <
      dist (v.point i) (u.point j) := by
  obtain ⟨q,hq,h₁⟩ := (h j).2.2.2.2.2 i
  have hd := mem_abroad.mp hq
  linarith only [h₁,hd,dist_triangle q.center (v.point i) (u.point j),
    dist_comm q.center (v.point i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
