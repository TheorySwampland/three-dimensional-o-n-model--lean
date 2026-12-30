module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region
import Mathlib.Tactic.Ring

/-! A common interior estimate for physical and stationary laws
controls the cost of inserting an additional fine observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

open Critical.Cut (box_subset)
variable {m n N s : ℕ} {v z : Site} {h : move z W ⊆ V}

variable {d D : ℝ}

abbrev Marginals (F : Type) [Fintype F] := ∀ N : ℕ, Law (Word F N)

def regularWord (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) : Marginals F :=
  fun N => field ν P (box N)

def Coherent (p : Marginals F) : Prop :=
  ∀ {n N : ℕ} {z : Site} (h : move z (box n) ⊆ box N), Image (p N) (p n) (crop h)

def InteriorCost (p : Marginals F) (K : F → Law C) (d D : ℝ) : Prop :=
  ∀ {m n N : ℕ} {U : Finset Site}, 2*m ≤ n → 4 ≤ n → n ≤ N → box n ⊆ U → U ⊆ box N →
    ∀ S : Finset Site, (tape (p N) K).mean (fun x =>
      |part (page K (box N) (p N) x) U (box m) S -
        part (page K (box N) (p N) x) (box n) (box m) S|) ≤ D*exp (-(d*n))

theorem Stable.interior (hs : Stable ν P K d D) : InteriorCost (regularWord ν P) K d D := by
  intro m n N U hm hn hN hu hv S
  have ht := hs hm hn hN hu hv S
  rw [field_tape] at ht
  exact ht

def insertCost (H : Finset Site → Finset Site → ℝ) (U : Finset Site) (v : Site)
    (S : Finset Site) := H U S - H U (insert v S)

def insertion (G : Book F C) (p : Law (↥V → F)) (U : Finset Site) (v : Site)
    (S : Finset Site) (x : ↥V → F × C) :=
  insertCost (G V p x) U v S

theorem page_absent {p : Law (↥V → F)} {x : ↥V → F × C} (hv : v ∉ U) :
    insertCost (page K V p x) U v S = 0 := by
  refine sub_eq_zero.mpr (page_mask K p x fun i hi => ?_)
  simp [show i ≠ v from fun he => hv (he ▸ hi)]

variable {p : Marginals F}

theorem InteriorCost.around (hs : InteriorCost p K d D)
    (hm : 2*m ≤ n) (hn : 4 ≤ n) (hN : n ≤ N) (hu : box n ⊆ U) (hv : U ⊆ box N)
    (v : Site) (S : Finset Site) :
    let H := page K (box N) (p N)
    (tape (p N) K).mean (fun x =>
      |(insertCost (H x) U v S - insertCost (H x) (U \ box m) v S) -
        (insertCost (H x) (box n) v S - insertCost (H x) (box n \ box m) v S)|) ≤
      2*D*exp (-(d*n)) := by
  intro H
  let X := tape (p N) K
  let g := fun T x => part (H x) U (box m) T - part (H x) (box n) (box m) T
  calc
    _ ≤ X.mean (fun x => |g S x| + |g (insert v S) x|) := by
      refine X.mean_mono fun x => le_trans (le_of_eq (congrArg abs ?_)) (abs_sub _ _)
      simp only [insertCost,g,part]
      ring
    _ ≤ D*exp (-(d*n)) + D*exp (-(d*n)) := by
      rw [X.mean_add]
      exact add_le_add (hs hm hn hN hu hv _) (hs hm hn hN hu hv _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
