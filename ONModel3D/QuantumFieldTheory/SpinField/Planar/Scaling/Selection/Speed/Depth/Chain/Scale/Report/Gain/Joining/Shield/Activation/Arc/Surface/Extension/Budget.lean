module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Registration

/-! Fix the finite book budget before choosing a registration. Complex evaluations have exactly the same norm as the original real coefficients on the fixed rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {v w : Atlas.Space}

local notation "S" => Grade.Sample t b η C A Δ

open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)

local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η

def allowance (b : Book κ) (H A : ℝ) :=
  max (Mixed.Terminal.desk b (0 : Module.End ℝ (κ → ℝ)) (AddMonoidHom.id ℝ) H).choose A

theorem allowance_pos (b : Book κ) (H A : ℝ) : 0 < allowance b H A :=
  (Mixed.Terminal.desk b (0 : Module.End ℝ (κ → ℝ)) (AddMonoidHom.id ℝ) H).choose_spec.pos.trans_le
    (le_max_left ..)

def itemBudget (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (y : Table.Map F.Tone) (d : (κ → ℝ) →L[ℝ] κ → ℝ) (Δ ε R : ℝ) :=
  let K := width F b
  let M := allowance b (bound F Δ * base t η) (matrixBound d)
  itemCost F K M (base t η) (bound F Δ) (height (sheetBound t η y) η)
    (mark t η) (slope F η) ε (1 + (16*K)*(36*F.period*R))

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem desk (hz : z ∈ domain r) (b : Book κ) (H : ℝ) :
    Desk b e.V (evaluate r z) H (allowance b H (matrixBound (D 0))) := by
  obtain ⟨M,hM,h⟩ : ∃ M, Desk b (0 : Module.End ℝ (κ → ℝ)) (AddMonoidHom.id ℝ) H M ∧
      M ≤ allowance b H (matrixBound (D 0)) :=
    ⟨_,(Mixed.Terminal.desk b (0 : Module.End ℝ (κ → ℝ)) (AddMonoidHom.id ℝ) H).choose_spec,
      le_max_left ..⟩
  refine ⟨hM.large.trans h,hM.rows.trans h,fun i j => (e.entries z hz i j).trans (le_max_right ..),
    fun i => (hM.left i).trans h,fun i => (hM.right i).trans h,fun i k => ?_,fun i k => ?_⟩
  · rw [eval_const]
    exact (hM.front i k).trans h
  rw [eval_const]
  exact (hM.rear i k).trans h

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
