module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same nonzero support at both pivots. All four graph
inequalities are now copies of a single circular arc, so there
are no switching points at either station. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Metric Biarc Pivot
open Pivot.Tent (Data View outer chip viewing shifted_distance)
open scoped RealInnerProductSpace

def single (f : Frame) (a : ℝ) : Patch :=
  let s := Support.based f a
  ⟨s,s,s,s⟩

variable {f k j : Frame} {a e x L r : ℝ} {Y : Set Space}

theorem single_agrees (f : Frame) (a : ℝ) (y : Space) :
    (single f a).agrees (Support.based f a) y := by
  exact ⟨⟨fun h => h.elim id And.left,Or.inl⟩,⟨And.left,fun h => ⟨h,.inl h⟩⟩⟩

theorem single_below (f : Frame) (a : ℝ) :
    (single f a).below = (Support.based f a).lower := by
  simp only [single,Patch.below,inter_self,union_self]

theorem single_station (g : Data f 10 a x L)
    (hk : Choice f k a 10 (x-e*(L/32)) L e) (hr : L ≤ r) (ht : 2*r ≤ 1/10^22)
    (hy : View f a a x L Y) :
    Station (single f a) k Y r (Tent.turn L) (chip L) (Tent.width L) a := by
  have hp := g.length.1
  have hh : (Support.based f a).radial k ≠ 0 := by
    rw [← hk.same]
    change a+⟪k.pole a,k.base⟫ ≠ 0
    rw [Frame.pole,inner_add_left,real_inner_smul_left,k.nb,k.bb]
    intro he
    exact g.curved' (by linarith only [he])
  have hs := (Support.based_form f g.floor hp.le).visible hk
    ⟨hr,by linarith only [ht]⟩ hh
  refine ⟨g.anchor hk,ht,⟨hs,hs,hs,hs⟩,viewing hk hr hy,
    ⟨by unfold chip; positivity,by unfold chip; linarith only [hp,hr]⟩,
    g.floor,g.curved',?_,fun y _ _ _ => single_agrees f a y⟩
  intro y _ _
  rw [hk.same]
  exact single_agrees f a y

theorem single_relay (g : Data f 10 a x L)
    (hk : Choice f k a 10 (x-1*(L/32)) L 1)
    (hj : Choice f j a 10 (x-(-1)*(L/32)) L (-1)) :
    Relay k j L (4*outer) (chip L) := by
  have hl := g.length.1
  refine ⟨by unfold chip; positivity,by unfold chip; linarith only [hl],
    by unfold outer; linarith only [g.length.2],by norm_num [outer],?_,?_⟩
  · have h₁ := shifted_distance f x (x-1*(L/32)) k.base
    have h₂ := shifted_distance f x (x-(-1)*(L/32)) j.base
    rw [sub_sub_cancel,abs_of_pos (by linarith only [hl] : 0 < 1*(L/32))] at h₁
    rw [sub_sub_cancel,abs_of_neg (by linarith only [hl] : -1*(L/32) < 0)] at h₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (center f x) _).trans ?_
    rw [norm_sub_rev (center f x)]
    linarith only [h₁,h₂,hk.near,hj.near,hl]
  have h₁ := hk.tangent
  have h₂ := hj.tangent
  rw [one_smul] at h₁
  rw [neg_smul,one_smul] at h₂
  have hh : k.tangent+j.tangent =
      (k.tangent-f.tangent)+(j.tangent- -f.tangent) := by abel
  rw [hh]
  exact (norm_add_le ..).trans (by linarith only [h₁,h₂,g.length.2])

theorem single_pair (g : Data f 10 a x L) (hy : View f a a x L Y)
    (hn : Disjoint (stereo ⁻¹' (single f a).below) (stereo ⁻¹' Y)) :
    ∃ k j, Pair (single f a) Y (Tent.window f x L) k j L (4*outer) outer
      (Tent.turn L) (chip L) (Tent.width L) a a := by
  have hi := abs_le.mp g.start
  obtain ⟨k,hk⟩ := choose_forward g.floor g.gap.ne (y := x-1*(L/32))
    (abs_le.mpr (by constructor <;> linarith only [hi.1,hi.2,g.length.1])) g.length f
  obtain ⟨j,hj⟩ := choose_backward g.floor g.gap.ne (y := x-(-1)*(L/32))
    (abs_le.mpr (by constructor <;> linarith only [hi.1,hi.2,g.length.1])) g.length f
  have hu := g.upright.floor
  refine ⟨k,j,single_relay g hk hj,single_station g hk le_rfl
    (by linarith only [g.length.2]) hy,single_station g hj
      (by unfold outer; linarith only [g.length.2]) (by norm_num [outer]) hy,
    ⟨hu,hu,hu,hu⟩,by norm_num [outer],?_,g.enclosed,?_,by norm_num [outer],?_,hn⟩
  · intro z hz
    have hh := shifted_distance f x (x-1*(L/32)) k.base
    rw [sub_sub_cancel,abs_of_pos (by linarith only [g.length.1] : 0 < 1*(L/32))] at hh
    exact (norm_sub_le_norm_sub_add_norm_sub _ k.base _).trans_lt
      (by linarith only [show ‖stereo z-k.base‖ < L from hz,hh,hk.near,g.length.1])
  · refine (norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans ?_
    unfold outer
    linarith only [hj.base,g.pole,g.length.2]
  exact fun _ hz => (hy.near _ hz).trans_lt (by linarith only [g.length.1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
