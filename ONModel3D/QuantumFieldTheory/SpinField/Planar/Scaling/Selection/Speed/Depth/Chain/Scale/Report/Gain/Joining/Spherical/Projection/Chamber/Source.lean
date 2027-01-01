module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Center

/-! Construct both bounded entries for the actual point transition.
On the retained pure columns the vacuum scalar is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

variable (d : Projection.Signed.Data E)

local notation "full" => d.split 1 (by norm_num)
local notation "plus" => d.projection 1 (by norm_num)
local notation "minus" => d.projection (-1) (by norm_num)

set_option maxHeartbeats 900000

variable (v : N Graph) (D : State E (N Graph) →L[ℝ] State E (N Graph))
    (o : Projection.Section E W) (h : ε^2 = 1)

local notation "α" => (1:ℝ)
local notation "ω" => (-1:ℝ)
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

variable {c : ℝ} (hi : ∀ x, ‖d.spin x‖ = ‖x‖)

include hi in
theorem background (s : J →L[ℝ] d.space 1) (hv : Polarity.neg v = v)
    (hc : ‖v‖ ≤ c) (hd : Carrier.Blind D) :
    let p := Carrier.ingress plus full
    let u := Tower.Gate.rep plus full s
    let T := transfer d v D full h₊
    (∃ (i : Carrier.Entry (sheet 1) p u (rate d c))
       (j : Carrier.Entry (sheet 1) (full).pull (p.comp u) (rate d c)),
          Carrier.pass i j (compress h₊ D) = T) ∧ Carrier.Blind T := by
  let p := Carrier.ingress plus full
  let u := Tower.Gate.rep plus full s
  have hp : ‖p‖ ≤ rate d c := (le_max_left ..).trans (le_max_right ..)
  let i := source p u (d.value.comp (full).push) ((axis h₊).pull v) hp (price d v hc) (mass_rep d s)
  let j := target p (full).pull u (sheet 1) (rate_one d c) ((positive d).contract hi h₊)
  have ht : Carrier.pass i j (compress h₊ D) = transfer d v D full h₊ := by
    apply ContinuousLinearMap.ext
    intro x
    unfold i j
    rw [pass]
    unfold p
    rw [source_full d v hv x]
    rfl
  exact ⟨⟨i,j,ht⟩,ht ▸ pass_blind p (full).pull u _ _ hp (price d v hc) (mass_rep d s)
    (rate_one d c) ((positive d).contract hi h₊) h₊ D hd⟩

include hi in
theorem magnetic (c : ℝ) (s : J →L[ℝ] d.space (-1)) (hd : Carrier.Blind D) :
    let p := (minus).push
    let T := transfer d v D minus h₋
    (∃ (i : Carrier.Entry (sheet (-1)) p s (rate d c))
       (j : Carrier.Entry (sheet (-1)) (minus).pull (p.comp s) (rate d c)),
          Carrier.pass i j (compress h₋ D) = T) ∧ Carrier.Blind T := by
  let p := (minus).push
  have hp : ‖p‖ ≤ rate d c := (d.space (-1)).norm_subtypeL_le.trans (rate_one d c)
  let a : ↥(d.space (-1)) →L[ℝ] ℝ := 0
  let w : sheet (-1) := 0
  have hv : 1 + ‖a‖*‖w‖ ≤ rate d c := by
    rw [show ‖w‖ = 0 from norm_zero,mul_zero,add_zero]
    exact rate_one d c
  have hs : ∀ y, a (s y) = 0 := fun _ => rfl
  let i := source p s a w hp hv hs
  let j := target p (minus).pull s (sheet (-1)) (rate_one d c) ((negative d).contract hi h₋)
  have ht : Carrier.pass i j (compress h₋ D) = transfer d v D minus h₋ := by
    apply ContinuousLinearMap.ext
    intro x
    unfold i j
    rw [pass]
    unfold p a w
    rw [source_odd d v x]
    rfl
  exact ⟨⟨i,j,ht⟩,ht ▸ pass_blind p (minus).pull s a w hp hv hs
    (rate_one d c) ((negative d).contract hi h₋) h₋ D hd⟩

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
