module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
import Mathlib.Tactic.Linarith

/-! Inside the inverted ball every pad has a common upper diameter and the extra point has a fixed positive unit. Its expense is therefore bounded uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Network Network.Flow
open Network.Flow.Room (Proper)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Selection.Letter.Period.Magnetic.Short (Cloud locations units)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Selection.Letter.Period.Magnetic.Insertion (depth colorAt)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {d s a : Spacing} {w : Flow.Family} {x y : Point 2}

set_option maxHeartbeats 950000

open Network.Flow.Room (seed count_pad)
open Network.Volume (unitVolume)
open Exterior (reflected)
local notation "v₀" => imageWord w x s
local notation "u₀" => pad v₀ (y,s)

theorem Distant.inner (h : Distant F w x) (hf : 0 < F.protect) (i : Fin w.1) :
    QFTInfra.Foundation.radius (reflected (locations w) x i) ≤ 1 := by
  have hn : locations w i ≠ x := fun he => h.excludes hf ⟨i,he⟩
  have hr : QFTInfra.Foundation.radius (reflected (locations w) x i) =
      (QFTInfra.Foundation.radius (locations w i - x))⁻¹ :=
    UniqueCFT.Kelvin.radius_inv (sub_ne_zero.mpr hn)
  exact hr.trans_le (inv_le_one_of_one_le₀ (h.positive hf i).le)

theorem Units.diameter (h : Units F w x s) (hf : 1 ≤ F.protect)
    (hy : QFTInfra.Foundation.radius y ≤ s.val) (B : ℝ) : breadth B u₀.2 ≤ 2 := by
  have hp (i : Fin u₀.1) : QFTInfra.Foundation.radius ((u₀.2 i).center - 0) ≤ 1 ∧
      (u₀.2 i).last B ≤ 1 := by
    rw [sub_zero]
    cases i using Fin.addCases with
    | left i =>
      simp only [pad,Flow.join,Fin.append_left]
      exact ⟨h.pole.inner (zero_lt_one.trans_le hf) i,h.one hf⟩
    | right i =>
      change Fin 1 at i
      simp only [pad,Flow.join,Fin.append_right]
      exact ⟨hy.trans (h.one hf),h.one hf⟩
  refine breadth_le zero_le_two (fun i => (hp i).2.trans one_le_two) fun i j => ?_
  refine (Room.triangle _ 0 _).trans ?_
  rw [Network.Flow.radius_flip 0]
  linarith only [(hp i).1,(hp j).1]

def padCost (B : ℝ) (v : Flow.Family) (s : Spacing) :=
  1 + ((v.1+1 : ℕ) : ℝ) + count v.2 +
    gapRate B * (gaps v.2 2 + unitVolume * Real.log (2/s.val))

theorem Units.price (h : Units F w x s) (hf : 1 ≤ F.protect)
    (hy : QFTInfra.Foundation.radius y ≤ s.val) (B : ℝ) :
    expense B u₀.2 ≤ padCost B v₀ s := by
  have hg := omega_mono (z := fun i => (u₀.2 i).center)
    (fun i => (u₀.2 i).first_pos) (h.diameter hf hy B)
  have he : gaps (seed (y,s)).2 2 ≤ unitVolume * Real.log (2/s.val) := by
    rw [← omega_single y s.property ((h.one hf).trans one_le_two)]
    exact omega_dom (z := fun _ : Fin 1 => y) (s := fun _ : Fin 1 => s.val)
      (z' := fun _ : Unit => y) (s' := fun _ : Unit => s.val)
      (fun _ => ⟨(),rfl,le_rfl⟩) (fun _ => s.property) (fun _ => s.property) _
  rw [expense,count_pad,padCost,Fintype.card_fin]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (gapRate_pos B).le)
  exact hg.trans ((Slot.gaps_join v₀ (seed (y,s)) 2).trans (add_le_add le_rfl he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
