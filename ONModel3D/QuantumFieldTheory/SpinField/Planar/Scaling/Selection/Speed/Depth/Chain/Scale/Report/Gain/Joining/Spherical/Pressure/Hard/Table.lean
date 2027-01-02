module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Witness.Silent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Test a true singleton against any separated plain exterior. A finite
family of supports at one common cutoff suffices for all arguments
of this functional, including the non-atomic graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

open Spherical.Projection
open Spherical.Projection.Registration
open Network.Flow.Mark (moment word)
open Letter.Period.Magnetic.Short (locations)

variable {O : Graph} {r' : ℝ} {i : Fin 2} {y : Point 2}

open Pressure.Convolution (lift project read Carried)
open Pressure.Convolution.Raw (Priced)
open Spherical.Projection.Unroll.Witness (Silent joined)
open Letter.Period.Magnetic (N)
open Atlas (Cell)
variable {j : Cell n} {D : ℝ}
local notation "σ" => (1/(n:ℝ))

def far (j : Cell n) (O : Graph) :=
  ∀ k, M.radius*σ + M.guard*O.finalScale F.ratio.val k < dist (O.point k) j.center

def centers (j : Cell n) (O : Graph) : Unit ⊕ Fin O.word.1 → Atlas.Space :=
  Sum.elim (fun _ => j.center) O.point

omit [Fintype κ] in
theorem adjoin (hr : M.radius*σ ≤ 1) (ht : F.Tuned O.word) (hp : Plain O.word)
    (ho : Patch.Cut.Packed M O) (hf : far M j O)
    (hg : M.Valid Cell.center σ {j} g) :
    M.Valid (centers j O) (1/M.radius) univ (Patch.union g O) := by
  have hc := joined hr ho hf hg
  refine ⟨?_,hc.safety,hc.internal,?_,?_⟩ <;> intro k <;>
    obtain ⟨⟨s,k⟩,rfl⟩ := (Registration.position (Patch.pair g O)).surjective k
  · simp only [Patch.union,pool_item]
    cases s
    · exact hg.1 _
    exact ht _
  · simp only [Patch.union,pool_item]
    cases s
    · exact hg.2.2.2.1 _
    intro h
    exact (h (hp _)).elim
  simp only [Patch.union,pool_point,pool_final]
  rw [mul_one_div,div_self M.radius_pos.ne']
  cases s
  · exact ⟨.inl (),mem_univ _,(Arm.old hg _).trans hr⟩
  refine ⟨.inr k,mem_univ _,?_⟩
  change dist (O.point k) (O.point k) + _ ≤ 1
  rw [dist_self,zero_add]
  exact ho.small _

def Reads (j : Cell n) (O : Graph) (L : Table.Map Graph) :=
  ∀ g, M.Valid Cell.center σ {j} g →
    N.eval _ (M.raw σ g) L = globalAt p M (Patch.union g O)

theorem readers (hn : 0 < n) (hr : M.radius*σ ≤ 1) (h : Fit F)
    (hd : ∀ {I : Type} (u : I → Atlas.Space) (v : Finset I), Priced p M u (1/M.radius) v D)
    (ht : F.Tuned O.word) (hp : Plain O.word) (ho : Patch.Cut.Packed M O)
    (hf : far M j O) : ∃ L : Table.Map Graph, Reads M p j O L := by
  have hc := hd (centers j O) univ
  have hs : M.radius*(1/M.radius) ≤ 1 := by rw [mul_one_div,div_self M.radius_pos.ne']
  have hw := hc.symmetric h hs
  let y := project M (1/M.radius) (M.raw (1/M.radius) O)
  have hσ : 0 < σ := by positivity
  obtain ⟨L,hL⟩ := Convolution.lift_tested M hσ (1/M.radius) hc.table hw y
  refine ⟨L,fun g hg => ?_⟩
  refine (hL _).symm.trans ?_
  dsimp only [y]
  rw [Convolution.lift_raw_eq,← Convolution.project_product,
    Convolution.combine_raw,Convolution.read_project]
  exact hc.actual (adjoin M hr ht hp ho hf hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
