module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Interval

/-! Carry any inserted input from an arbitrary starting mark through a consecutive segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

namespace Route

variable (h : Route S d n)
    {f : (h.panel i).I → Direction}
    (hf : (h.panel i).Tracked S d m X f)
    (hz : (h.panel i).charge.mass d.k d.r f ≤ z)

include hf hz

theorem progress {t : ℕ} (hj : i+(t+1) ≤ n) (hm : m+(t+1) ≤ d.m) :
    ∃ g, (h.panel (i+(t+1))).Tracked S d (m+(t+1)) (S.transfer i (i+(t+1)) X) g ∧
      (h.panel (i+(t+1))).cost d g ≤ d.total z (t+1) := by
  induction t with
  | zero =>
    have hj' : i < n := hj
    let a := h.stage i hj'
    rw [S.transfer_step le_rfl,S.transfer_empty le_rfl,LinearMap.id_apply]
    exact ⟨_,a.track (by omega) hf,(a.first (by omega) hf hz).trans_eq (d.first z)⟩
  | succ t ih =>
    obtain ⟨g,hg,hg'⟩ := ih (by omega) (by omega)
    have hj' : i+(t+1) < n := hj
    let a := h.stage (i+(t+1)) hj'
    rw [Nat.add_succ i (t+1),S.transfer_step (Nat.le_add_right ..)]
    refine ⟨_,a.track (n := m+(t+1)) (by omega) hg,?_⟩
    exact (a.later (n := m+(t+1)) (by omega) hg (h.valid _ hj' (by omega))).trans
      ((add_le_add_left (d.amplify hg') _).trans (d.step z _))

theorem run (hi : i ≤ n) (hm : m+(n-i) ≤ d.m) :
    ∃ g, (h.panel n).Tracked S d (m+(n-i)) (S.transfer i n X) g ∧
      (h.panel n).charge.mass d.k d.r g ≤ d.total z (n-i) := by
  by_cases hh : i = n
  · subst n
    rw [Nat.sub_self,Nat.add_zero,S.transfer_empty le_rfl,LinearMap.id_apply]
    exact ⟨f,hf,hz.trans (d.initial (((h.panel i).charge.mass_pos ..).trans hz))⟩
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [ht] at hm ⊢
  have he : i+(t+1) = n := by omega
  have hr := h.progress hf hz he.le hm
  rw [he] at hr
  obtain ⟨g,hg,hc⟩ := hr
  exact ⟨g,hg,((h.panel n).mass_le d g).trans hc⟩

end Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
