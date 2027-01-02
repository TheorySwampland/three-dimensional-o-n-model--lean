module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Guard
import Mathlib.Tactic.Linarith

/-! Charge every newly connected output site once. The supplied finite attachment identifies a neighbor in the previous support or among the already reached sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Finset
open Shield.Lattice (size size_pos size_later size_self axis axis_dist axis_mul point)
open Stress.Fixed.Construction.Mesh.Root.Block (width index center)
open Acceleration.Register (Geometry width_real)
open scoped Classical
set_option maxHeartbeats 900000

namespace Window

variable {m j : ℕ} {r H u δ d : ℝ} {L : Experiment.Layout m} {A : Finset L.Index}
    {X Y V : Finset Site} {x y : Site}
    (w : Window m)
local notation "W" => (width m:ℝ)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
variable {a b c : Cloud} {A₀ K : ℝ}

variable {w}

theorem Guard.connect (h : w.Guard a j V) (hx : x ∈ V) (he : ‖y-x‖ ≤ H)
    (hK : 1 ≤ K) (hh : 32*H + 32 ≤ K) :
    ∃ b, Growth a b (tax K) ∧ w.Guard b j (Insert.insert y V) := by
  obtain ⟨i,hi,hd⟩ := h x hx
  have hp := w.positive_pitch j
  have hg : dist (w.atCell j y) (a.point i) ≤ K * w.pitch j := by
    rw [← dist_eq_norm] at he
    have hf := (w.dist_cell j y x).trans
      (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) hp.le))
    refine (dist_triangle _ (w.atCell j x) _).trans ?_
    linarith only [hf,hd,mul_le_mul_of_nonneg_right hh hp.le]
  have hf := grow a i (w.norm_cell j y) hp (hi.trans (le_mul_of_one_le_left hp.le hK)) hg hK
  exact ⟨_,hf,(h.preserve hf).insert ⟨Sum.inr (),rfl,le_rfl⟩⟩

theorem Guard.network (h : w.Guard a j V) (hx : Linked H V X)
    (hK : 1 ≤ K) (hh : 32*H + 32 ≤ K) :
    ∃ b, Growth a b (X.card * tax K) ∧ w.Guard b j (V ∪ X) := by
  induction X using Finset.strongInductionOn generalizing V a with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|hn
    · exact ⟨a,by simpa using Growth.identity a,by simpa using h⟩
    obtain ⟨x,hx₀,y,hy,he⟩ := hx X Subset.rfl hn
    simp at hy
    obtain ⟨b,hb,hb'⟩ := h.connect hy he hK hh
    obtain ⟨c,hc,hc'⟩ := ih _ (erase_ssubset hx₀) hb' (hx.erase x)
    rw [show Insert.insert x V ∪ X.erase x = V ∪ X by
      rw [insert_union,← union_insert,insert_erase hx₀]] at hc'
    refine ⟨c,(hb.trans hc).raise ?_,hc'⟩
    have hcard : (X.card:ℝ) = 1 + (X.erase x).card := by
      rw [add_comm]
      exact_mod_cast (card_erase_add_one hx₀).symm
    rw [hcard,add_mul,one_mul]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
