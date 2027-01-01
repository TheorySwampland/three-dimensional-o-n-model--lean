module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.High
import Mathlib.Tactic.Linarith

/-! Every non-point column has a summable price and stays within the patch
of its parent cells. The estimate is preserved by the two placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

section

variable {X Y : Type} {g : Canvas X} {l : Canvas Y}
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {i : Finset X} {j : Finset Y} {N : Y → Finset X} {d : ℝ}
    (T U : ↥(g.space ℝ (fun _ => V)) →L[ℝ] ↥(l.space ℝ (fun _ => W))) (z : V)

private theorem half_column (ht : Canvas.Column T N d i z) (hu : Canvas.Column U N d i z) :
    Canvas.Column ((2:ℝ)⁻¹ • (T + U)) N d i z := by
  have h (t : Finset Y) :
      Canvas.amount ((2:ℝ)⁻¹ • (T + U)) i z t ≤
        (2:ℝ)⁻¹ * (Canvas.amount T i z t + Canvas.amount U i z t) := by
    simp only [Canvas.amount,_root_.smul_apply,_root_.add_apply,map_smul,map_add,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr two_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr two_pos.le)
  constructor
  · refine (sum_le_sum fun t _ => h t).trans ?_
    rw [← Finset.mul_sum,sum_add_distrib]
    linarith only [ht.1,hu.1]
  intro t ht' hn
  by_cases he : Canvas.amount T i z t = 0
  · apply hu.2 t ht'
    intro hf
    have hz := h t
    rw [he,hf,add_zero,mul_zero] at hz
    exact hn (le_antisymm hz (norm_nonneg _))
  exact ht.2 t ht' he

private theorem isolated_column (y : W) (hj : j ∈ l.live)
    (hv : T (g.inject ℝ (fun _ => V) i z) = l.inject ℝ (fun _ => W) j y)
    (hy : ‖y‖ ≤ d * ‖z‖) (hn : ∀ k ∈ j, ∃ u ∈ i, u ∈ N k) :
    Canvas.Column T N d i z := by
  have hz (k : Finset Y) (hk : k ≠ j) : Canvas.amount T i z k = 0 := by
    rw [Canvas.amount,hv,l.at_other ℝ (fun _ => W) hk,norm_zero]
  constructor
  · rw [sum_eq_single_of_mem j hj (fun k _ => hz k),Canvas.amount,hv,
      l.at_inject ℝ (fun _ => W) j hj]
    exact hy
  intro k _ hk
  have h : k = j := Classical.byContradiction fun h => hk (hz k h)
  exact h.symm ▸ hn

end

variable [CompleteSpace E] {i : Finset (Cell (n*b))} {γ : ℝ}

theorem branch_many (hp : M.exponent + γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * Real.exp (-(1/8*(b:ℝ))) ≤ 1)
    (htake : m.take i = 1) (hread : m.read i = 0)
    (hi : i ∈ active (n*b) A ha) (hm : 2 ≤ i.card) (z : Common E) :
    Canvas.Column ((q.transition x y m he).derivative 0)
      (Spherical.Projection.around n b 2) (2*D*Real.exp δ*(b:ℝ)^(-γ)) i z := by
  have ht : w.target {.inl i} ∈ (canvas n ha).live :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (seat_move w.anchor w.positive _).connected w.width ((by decide : 3 ≤ 4).trans w.scale)
        w.threshold (lone hi)⟩
  refine isolated_column _ z (operator w m i z) ht (q.derivative_put x y m he hi z)
    (q.multi_operator m hp hex htake hread hi hm z) ?_
  intro k hk
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ((Cost.alone_route w.positive w.anchor i).inside hk)
  exact ⟨u,hu,mem_filter.mpr ⟨mem_univ _,Cell.parent_dist w.positive u⟩⟩

theorem paired_many (hp : M.exponent + γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * Real.exp (-(1/8*(b:ℝ))) ≤ 1)
    (htake : m.take i = 1) (hread : m.read i = 0)
    (hi : i ∈ active (n*b) A ha) (hmulti : ∀ u : Cell (n*b), i ≠ {u}) (z : Common E) :
    Canvas.Column ((q.paired x y a m he).derivative 0)
      (Spherical.Projection.around n b 2) (2*D*Real.exp δ*(b:ℝ)^(-γ)) i z := by
  have hm : 2 ≤ i.card := by
    have hh := card_pos.mpr (active_connected _ hi).1
    have h : i.card ≠ 1 := fun e => (card_eq_one.mp e).elim fun u hu => hmulti u hu
    omega
  rw [q.paired_derivative]
  exact half_column _ _ z ((q.branch a false).branch_many x y m he hp hex htake hread hi hm z)
    ((q.branch a true).branch_many x y m he hp hex htake hread hi hm z)

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
