module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Source

/-! The input estimate on a partially read stationary law is needed only
for the common schedule. Compare the full word with a neighborhood of
the changed position or remove a distant central region. -/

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

/-- Keep just the observations in W while using the same underlying word. -/
def restrictedMass (p : Law (↥V → F)) (K : F → Law C) (x : ↥V → F) (z : ↥V → C)
    (W S : Finset Site) : ℝ :=
  p.mean fun w => ∏ i : ↥V with i.val ∈ W,
    if i.val ∈ S then (if w i = x i then 1 else 0) else (K (w i)).mass (z i)

def restrictedExchange (μ : Schedule) (v : Site) (p : Law (↥V → F)) (K : F → Law C)
    (W : Finset Site) (x : ↥V → F) (z : ↥V → C) : ℝ :=
  μ.change W v (fun S => log (restrictedMass p K x z W S))

theorem restrictedMass_all (p : Law (↥V → F)) (K : F → Law C) (x : ↥V → F) (z : ↥V → C)
    (S : Finset Site) :
    restrictedMass p K x z V S = mixedMass p K x z S := by
  have he : (univ : Finset ↥V).filter (fun i => i.val ∈ V) = univ :=
    filter_true_of_mem fun i _ => i.property
  rw [restrictedMass,mixedMass,he]

theorem restrictedExchange_all (μ : Schedule) (v : Site) (p : Law (↥V → F)) (K : F → Law C)
    (x : ↥V → F) (z : ↥V → C) :
    restrictedExchange μ v p K V x z = exchange μ v p K x z := by
  simp only [restrictedExchange,restrictedMass_all,exchange]

def Window (N s : ℕ) (v : Site) (W : Finset Site) : Prop :=
  16 ≤ s ∧ s ≤ N ∧ N ≤ 128*s ∧ v ∈ W ∧ W ⊆ box N ∧
    (W = (box s).map (Equiv.addLeft v).toEmbedding ∨ (W = box N \ box s ∧ v ∉ box (2*s)))

def stageScreen (μ : Schedule) {N : ℕ} (p : Law (Word F N)) (K : F → Law C) (c M : ℝ) : Prop :=
  ∀ (s : ℕ) (v : Site) (W : Finset Site), Window N s v W →
    (p.mean fun x => (batch K x).mean fun z =>
      |exchange μ v p K x z - restrictedExchange μ v p K W x z|) ≤ M * Real.exp (-(c*s))

def routeScreen (μ : Schedule) (N : ℕ) (c M : ℝ) :
    ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
      Route A F → Law (Word F N) → Prop
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K, p => stageScreen μ p K c M
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r, p =>
    stageScreen μ p K c M ∧ routeScreen μ N c M r (p.bind (batch K))

/-- A first moment bound at every intermediate alphabet. -/
def Screened [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} (μ : Schedule) (r : Route A (Word A m)) (p : Letters A)
    (hp : ∀ S x, 0 < entries p S x) (c M : ℝ) : Prop :=
  ∀ N : ℕ, routeScreen μ N c M r (blockTable p hp m N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
