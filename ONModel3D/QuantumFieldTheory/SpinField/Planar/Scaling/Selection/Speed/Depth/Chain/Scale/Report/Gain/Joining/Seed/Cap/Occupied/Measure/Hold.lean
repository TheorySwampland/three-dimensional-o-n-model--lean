module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Site
import Mathlib.Tactic.Linarith

/-! Keep the accumulated graphs stationary. The free set records all cells that may still occur in a measuring exchange, including all exterior components of the current family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure

open Finset Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (Separated union)
open Spherical.Pressure
open Spherical.Atlas (Cell)
open QFTInfra.Foundation (Point)
open Lens (View)
open Observe (Admitted)
open Grid.Reading (near Far)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {U : ℝ}
    {c : Point 2} {r : ℝ} {v : View F c r} {J g u : Graph}
    {b n : ℕ} {i : Cell (n*b)} {S t : Finset (Cell (n*b))} {side : Bool}

def span (M : Model F) (n : ℕ) := M.radius*((1/(n:ℝ))/2)

structure Room (v : View F c r) (M : Model F) (U : ℝ) (side : Bool)
    (J : Graph) (n : ℕ) (S : Finset (Cell (n*b))) : Prop where
  room : ∀ i ∈ S, span M n ≤ dist i.center (-v.axis)
  fits : ∀ t ⊆ S, ∀ f, Grid.Reading.near M n t f → Admitted v M U side J f

theorem Room.free (h : Room v M U side J n S) (hi : i ∈ S) : Free v M U side J n i :=
  ⟨h.room i hi,h.fits _ (singleton_subset_iff.mpr hi)⟩

structure Hold (v : View F c r) (M : Model F) (U : ℝ) (side : Bool)
    (J : Graph) (n : ℕ) (S : Finset (Cell (n*b))) (g : Graph) : Prop where
  admitted : Admitted v M U side J g
  outside : ∀ i ∈ S, ∀ j,
    span M n + M.guard*g.finalScale F.ratio.val j < dist i.center (g.point j)

theorem Hold.separated (h : Hold v M U side J n S g) (ht : t ⊆ S)
    (hu : Grid.Reading.near M n t u) : Separated M u g := by
  intro i j
  obtain ⟨x,hx,hp⟩ := hu.2.2.2.2 i
  have he := h.outside x (ht hx) j
  have hi := dist_triangle x.center (u.point i) (g.point j)
  rw [dist_comm x.center (u.point i)] at hi
  unfold span at he
  linarith only [hi,hp,he]

theorem close_pair {f : Graph} (hg : Grid.Reading.near M n {i} f) (hu : Grid.Reading.near M n t u)
    (hd : Grid.Reading.Far M n i t) : Separated M f u := by
  intro j k
  obtain ⟨x,hx,hj⟩ := hg.2.2.2.2 j
  rw [mem_singleton.mp hx] at hj
  obtain ⟨y,hy,hk⟩ := hu.2.2.2.2 k
  have h₁ := dist_triangle i.center (f.point j) y.center
  have h₂ := dist_triangle (f.point j) (u.point k) y.center
  rw [dist_comm i.center (f.point j)] at h₁
  linarith only [h₁,h₂,hj,hk,hd y hy]

theorem Hold.add (h : Hold v M U side J n S g) (hS : Room v M U side J n S)
    (hi : i ∈ S) (ht : t ⊆ S) (hu : Grid.Reading.near M n t u) (hd : Grid.Reading.Far M n i t) :
    Admitted v M U side J (union u g) ∧
      ∀ f, Grid.Reading.near M n {i} f → Separated M f (union u g) :=
  ⟨(hS.fits t ht u hu).multiply h.admitted (h.separated ht hu),
    fun _ hf => Belt.both (close_pair hf hu hd) (h.separated (singleton_subset_iff.mpr hi) hf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure
end
