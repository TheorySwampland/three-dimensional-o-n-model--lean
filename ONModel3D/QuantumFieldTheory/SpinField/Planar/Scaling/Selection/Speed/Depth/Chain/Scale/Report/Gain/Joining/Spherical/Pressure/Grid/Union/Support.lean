module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Product

/-! Extend the two-slot atom identities by normal tests on the
specified support. No representatives of the quotient are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

open Relabel
open Pressure.Convolution (Pulls)
open Global.Seed (Program Placed)

open Spherical.Projection
open Spherical.Projection.Registration (pool_count pool_length pool_extent)
open Real (exp)

variable {c : Wide}

theorem by_on {S : Finset Y} {x : N W} (hx : On S x) {f g : N W → ℝ}
    (hf : Tested f) (hg : Tested g) (b : Wide)
    (h : ∀ w, Located w → w.1.seen = S → f (atom b w) = g (atom b w)) :
    f x = g x := by
  obtain ⟨T,hT⟩ := hf
  obtain ⟨U,hU⟩ := hg
  rw [hT,hU]
  refine hx.congr fun w hw he => ?_
  have hh := h w hw he
  simp only [hT,hU,atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at hh
  exact mul_left_cancel₀ (Surface.charge_pos b w).ne' hh

theorem by_zero {S : Finset Y} {x : N W} (hx : On S x) {f : N W → ℝ}
    (hf : Tested f) (b : Wide)
    (h : ∀ w, Located w → w.1.seen = S → f (atom b w) = 0) : f x = 0 := by
  refine by_on (g := fun _ => 0) hx hf ⟨0,?_⟩ b h
  intro x
  rw [map_zero]

namespace Region

variable (q : Region M n) {S T : Finset (Cell n)}
    {x y : N (Surface.State (Cell n) Unit M n)}
    (hab : a.val ≤ b.val) (hac : a.val ≤ c.val) (hx : On S x) (hy : On T y)

include hab hac hx hy

theorem product_on :
    On (S ∪ T) (q.product a b c x y) := by
  intro U hU
  refine by_zero hx ((q.pull_left a b c y) U) b fun u hu hs => ?_
  refine by_zero hy ((q.pull_right a b c (atom b u)) U) c fun v hv ht => ?_
  rw [q.product_atom hab hac]
  split
  next hi =>
    rw [atom,map_smul,_root_.smul_apply,N.eval_dirac,hU _ (q.joined_located hi.1 hi.2)
      (show u.1.seen ∪ v.1.seen = S ∪ T by rw [hs,ht]),smul_zero]
  rw [map_zero]
  rfl

theorem product_release (hn : 0 < n) {u : Wide} (ha : M.loss ≤ u.val)
    (hu : u.val ≤ a.val) (r : ℝ) (hs : S ⊆ q.left) (ht : T ⊆ q.right) :
    release hn ha a r (q.product a b c x y) =
      Convolution.combine M r (release hn ha b r x) (release hn ha c r y) := by
  apply N.ext
  intro U
  refine by_on hx (((release_pulls hn ha a r).comp (q.pull_left a b c y)) U)
    (((Convolution.combine_left M r _).comp (release_pulls hn ha b r)) U) b
    fun z hz he => ?_
  refine by_on hy (((release_pulls hn ha a r).comp (q.pull_right a b c (atom b z))) U)
    (((Convolution.combine_right M r _).comp (release_pulls hn ha c r)) U) c
    fun w hw hf => ?_
  have hi : Inside q.left z := ⟨hz,he.symm ▸ hs⟩
  have hj : Inside q.right w := ⟨hw,hf.symm ▸ ht⟩
  dsimp only
  rw [q.product_atom hab hac,ite_eq_left (And.intro hi hj),release_atom hn ha a r hu,
    release_atom hn ha b r (hu.trans hab),release_atom hn ha c r (hu.trans hac),
    q.joined_val hi hj,Convolution.combine_raw]
  rfl

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
