module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Read

/-! The corrected tape in a genuine trial. The protected input cells
are read at their physical sites, including the identity step with
a singleton cell. -/

public section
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


theorem presents [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}
    {κ D : ℝ} {L : ℕ} (hr : Reports hp hq H)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hd : Disclosure (b ∘ Prod.snd) l) (hl : Lower p κ)
    (hb : ∀ w u, |log ((K w).mass u)| ≤ D)
    (hc : ∀ t (i : Cell R), i.val ∈ box (3*R+2*L) → ∀ k x,
      κ ≤ (T₀).rate J₀ j n t (k,i) x) :
    (T₀).Presents J₀ p q F j n L' L κ D where
  complete := complete h hd K phase
  exact := marginals h hp K b θ l phase F j n L' hr hK
  floor := hl
  positive := hq _
  top := rfl
  inside x i z := by
    have hz := box_subset h (grid (8*R) m (i,z)).property
    change Carrier.extend x.1 (grid (8*R) m (i,z)).val = _
    exact dite_eq_left hz
  outside x z he i hi := by
    change Carrier.extend x.1 i = Carrier.extend z.1 i
    by_cases hj : i ∈ box (8*R')
    · rw [Carrier.extend,Carrier.extend,dite_eq_left hj,dite_eq_left hj]
      exact congrFun he ⟨i,mem_sdiff.mpr ⟨hj,hi⟩⟩
    rw [Carrier.extend,Carrier.extend,dite_eq_right hj,dite_eq_right hj]
  likelihood x := likelihood h hp K x
  bounded x := hb x.1 x.2
  lower := hc
  reading t i _ x := read h hp K b θ l phase F j n L' t i x

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
