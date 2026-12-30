module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast

/-! A finite source for a common order of disclosure. Each step compares
the probabilities of the letters actually revealed, with no cost for
an unused private coordinate. The conditioning is on the terminal word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

def Schedule.change (μ : Schedule) (V : Finset Site) (v : Site) (H : Finset Site → ℝ) :=
  μ.mean V v fun S => H S - H (insert v S)

/-- Apply the channel independently at each position in the region. -/
def batch (K : F → Law C) (x : ↥V → F) : Law (↥V → C) :=
  Law.array fun i => K (x i)

/-- Probability of the fine letters on S and the coarse letters elsewhere. -/
def mixedMass (p : Law (↥V → F)) (K : F → Law C) (x : ↥V → F) (z : ↥V → C)
    (S : Finset Site) : ℝ :=
  p.mean fun w => ∏ i, if i.val ∈ S then (if w i = x i then 1 else 0) else (K (w i)).mass (z i)

theorem mixedMass_pos (p : Law (↥V → F)) (K : F → Law C) (x : ↥V → F) (z : ↥V → C)
    (S : Finset Site) : 0 < mixedMass p K x z S := by
  refine sum_pos' (fun w _ => mul_nonneg (p.positive w).le (prod_nonneg fun i _ => ?_))
    ⟨x,mem_univ _,mul_pos (p.positive _) (prod_pos fun i _ => ?_)⟩
  · split
    · split <;> simp
    exact ((K _).positive _).le
  · split
    · simp
    exact (K _).positive _

def exchange (μ : Schedule) (v : Site) (p : Law (↥V → F)) (K : F → Law C)
    (x : ↥V → F) (z : ↥V → C) : ℝ :=
  μ.change V v (fun S => log (mixedMass p K x z S))

/-- Conditional contribution of one pair of adjacent alphabets. -/
def stepSource (μ : Schedule) (v : Site) (p : Law (↥V → F)) (K : F → Law C)
    (T : C → A → ℝ) (q : Law (↥V → A)) (y : ↥V → A) : ℝ :=
  (p.mean fun x => (batch K x).mean fun z =>
    (∏ i, T (z i) (y i)) * exchange μ v p K x z) / q.mass y

def routeSource (μ : Schedule) (v : Site) (q : Law (↥V → A)) :
    ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
      Route A F → Law (↥V → F) → (↥V → A) → ℝ
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K, p =>
    stepSource μ v p K (fun z b => if z = b then 1 else 0) q
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r, p =>
    stepSource μ v p K (fun z => (r.kernel z).mass) q +
      routeSource μ v q r (p.bind (batch K))

variable [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ}

def blockTable (p : Letters A) (hp : ∀ S x, 0 < entries p S x) (m N : ℕ) :
    Law (Word (Word A m) N) where
  mass x := entries p (box (combine N m)) ((group A N m).symm x)
  positive _ := hp _ _
  total := (Equiv.sum_comp (group A N m).symm (entries p (box (combine N m)))).trans
    (Meet.Reading.total p _)

/-- The uncentered source at the origin. At a stationary law use q = p. -/
def source [Nonempty A] (μ : Schedule) (r : Route A (Word A m)) (p q : Letters A)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x) (N : ℕ) :
    Word A N → ℝ :=
  routeSource μ 0 (table q hq (box N)) r (blockTable p hp m N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
