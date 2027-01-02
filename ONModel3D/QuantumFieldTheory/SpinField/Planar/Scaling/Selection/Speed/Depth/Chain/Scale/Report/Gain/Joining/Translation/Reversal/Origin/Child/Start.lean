module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child.Stock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Linked

/-! The first marked support is linked to the fixed word. Its generating sum has a bound independent of the outer volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child

open Network Network.Flow Finset
open Acceleration.Support (Space)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course Stock)
open Translation.Packet (packets grid seedRegister seed_current)
open Translation.Attach (starts)
open scoped Classical

variable {κ B : Type} [Fintype B] {F : Frame κ} {u r H δ : ℝ} {m a : ℕ}
    {U V R X Y W : Finset Site} (C : Course F B m a u r H δ)

open Shield.Frontier.Letter (site_budget)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Translation.Packet (grid_hit grid_link grid_capacity capacity)
open Translation.Attach (hits_card)
open Real (exp)

local notation "L₀" => grid (C.area 0) C.scheme.geometry.positive.le
local notation "P₀" => starts (L₀) (seedRegister m R) (C.area 0)

theorem start_linked (hw : W ∈ P₀) : Linked H R W := by
  have h := (mem_filter.mp hw).2
  rw [seed_current] at h
  intro U hu hn
  obtain ⟨x,hx,ha⟩ := h U hu hn
  refine ⟨x,hx,?_⟩
  rcases ha with h₀|⟨y,hy,hy',hx⟩
  · obtain ⟨y,hy,hy'⟩ := ((grid_hit C.scheme.geometry.positive.le).mp h₀).2
    exact ⟨y,mem_union_left _ hy,hy'⟩
  exact ⟨y,mem_union_right _ (mem_sdiff.mpr ⟨hy,hy'⟩),
    ((grid_link C.scheme.geometry.positive.le).mp hx).2⟩

theorem start_budget {z : ℝ} (hz : 0 ≤ z) (ht : exp (2*z*capacity H) ≤ 2) :
    ∑ W : ↥(P₀), z^W.val.card ≤ exp (2*z*capacity H*R.card) := by
  have hh := hits_card (grid_capacity (C.area 0) C.scheme.geometry.positive.le) (C.area 0)
  have hd (i : Site) (_ : i ∈ C.area 0) :
      ((L₀).neighbors (C.area 0) (fun x => {x}) i).card ≤ capacity H := by
    have he := hh {i}
    rw [card_singleton,mul_one] at he
    exact he
  have hs := hh R
  have h := site_budget hz ht hd hs
  rw [← sum_attach] at h
  unfold starts
  rw [seed_current]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child
end
