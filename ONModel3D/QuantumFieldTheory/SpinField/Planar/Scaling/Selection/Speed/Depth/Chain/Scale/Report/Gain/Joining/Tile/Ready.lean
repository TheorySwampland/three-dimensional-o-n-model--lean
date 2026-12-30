module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Present
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Lower
import Mathlib.Tactic.Positivity

/-! The actual joint experiment supplies every finite sample and
local-probability hypothesis of a draw, uniformly over all box sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r R R' : ℕ}

open History (Disclosure Stage grade)
open Draw (Tape Cell)
open Trial (Joint)

variable [Fintype U] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Θ] {p : Letters A}

variable (h : combine (8*R) m ≤ 8*R') (hp : ∀ S y, 0 < entries p S y)
    (K : Word A m → Law U) (b : U → B) (θ : Law Θ)
    (l : List (Stage (Word A m × U))) (phase : Θ → Fin l.length → Site)
    (F : ∀ k, Word A k → ℝ) (j n L' : ℕ)

local notation "J₀" => joint h hp K b θ l phase F j n L'
local notation "T₀" => format h l b K phase


variable [Nonempty U]

/-- The same bound works for every box and every phase. -/
def floor (A U : Type) [Fintype A] [Fintype U] (m : ℕ) (κ δ : ℝ) : ℝ :=
  min κ (κ^(box m).card * δ / Fintype.card (Word A m × U))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem floor_pos {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    0 < floor A U m κ δ := by
  unfold floor
  positivity

theorem ready [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}
    {κ δ : ℝ} (hr : Reports hp hq H)
    (hr' : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hd : Disclosure (b ∘ Prod.snd) l) (hκ : 0 < κ) (hl : Lower p κ)
    (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u) (L : ℕ) :
    (T₀).Presents J₀ p q F j n L' L (floor A U m κ δ) |log δ| := by
  refine presents h hp K b θ l phase F j n L' hr hr' hd ?_ ?_ ?_
  · intro S u E hE
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (floor_pos (A := A) (U := U) (m := m) hκ hδ).le
        (show floor A U m κ δ ≤ κ from min_le_left _ _) _)) bot_le).trans (hl S u E hE)
  · intro w u
    have hu := (K w).le_one u
    rw [abs_of_nonpos (Real.log_nonpos ((K w).positive u).le hu),
      abs_of_nonpos (Real.log_nonpos hδ.le ((hK w u).trans hu))]
    exact neg_le_neg (Real.log_le_log hδ (hK w u))
  · have hc : Comparable T₀ (J₀).Q (κ^(box m).card * δ) :=
      fun _ _ _ he hk => replace_cost hp hκ hl hδ hK he hk
    intro t i _ k x
    exact (min_le_right _ _).trans
      (rate_lower (J := J₀) (complete h hd K phase) hc j n t (k,i) x)

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
