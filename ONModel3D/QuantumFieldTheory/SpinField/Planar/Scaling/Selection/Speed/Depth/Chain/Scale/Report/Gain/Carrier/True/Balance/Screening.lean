module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Locale
import Mathlib.Tactic.Positivity

/-! A common schedule passes the uniform insertion estimate to
the first moment of its exchange, with the original exponential rate. -/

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

variable {d D : ℝ} {p : Marginals F}

def Restricted (H : Finset Site → Finset Site → ℝ) : Prop :=
  ∀ ⦃U S T⦄, (∀ i ∈ U, i ∈ S ↔ i ∈ T) → H U S = H U T

variable {H : Finset Site → Finset Site → ℝ}

theorem Restricted.insert (h : Restricted H) (v : Site) {S T : Finset Site}
    (he : ∀ i ∈ U, i ∈ S ↔ i ∈ T) :
    insertCost H U v S = insertCost H U v T := by
  rw [insertCost,insertCost,h he]
  exact congrArg (_ - ·) (h fun i hi => by rw [mem_insert,mem_insert,he i hi])

theorem Restricted.charge (h : Restricted H) (μ : Schedule) (hv : v ∈ U) (hu : U ⊆ V) :
    μ.change U v (H U) = μ.mean V v (insertCost H U v) := by
  change μ.mean U v (insertCost H U v) = _
  rw [← μ.restrict hv hu]
  exact μ.congr (hu hv) fun _ _ _ => h.insert v fun i hi => by simp [hi]

theorem Schedule.first {X : Type} [Fintype X] {p : Law X} {M : ℝ} (μ : Schedule)
    (hv : v ∈ V) (hM : 0 ≤ M) (f : Finset Site → X → ℝ)
    (hf : ∀ S, p.mean (fun x => |f S x|) ≤ M) :
    p.mean (fun x => |μ.mean V v (fun S => f S x)|) ≤ M := by
  have he := μ.moment (p := p) (k := 1) hv hM f
    (fun S _ => ⟨hM,by simpa only [pow_one] using hf S⟩)
  simpa only [pow_one] using he.bound

theorem LocalEntries.stage {q : Law (Word F N)} (he : LocalEntries (page K) q K d D)
    (hD : 0 ≤ D) (μ : Schedule) : stageScreen μ q K d D := by
  intro s v W hw
  have hv := hw.2.2.2.1
  have hW := hw.2.2.2.2.1
  have h := μ.first (p := tape q K) (hW hv) (by positivity : 0 ≤ D*exp (-(d*s)))
    (fun S x => insertion (page K) q (box N) v S x - insertion (page K) q W v S x) (he hw)
  have hx (x : Word (F × C) N) : Restricted (page K (box N) q x) :=
    fun _ _ _ h => page_mask K q x h
  have ht (x : Word (F × C) N) :
      μ.mean (box N) v (fun S => insertion (page K) q (box N) v S x -
        insertion (page K) q W v S x) =
        exchange μ v q K (Prod.fst ∘ x) (Prod.snd ∘ x) -
        restrictedExchange μ v q K W (Prod.fst ∘ x) (Prod.snd ∘ x) := by
    rw [← page_change]
    change μ.mean (box N) v (insertCost (page K (box N) q x) (box N) v -
      insertCost (page K (box N) q x) W v) =
      _ - μ.change W v (page K (box N) q x W)
    rw [map_sub,(hx x).charge μ hv hW]
    rfl
  rw [tape_mean] at h
  simp only [ht] at h
  exact h

theorem InteriorCost.stage (hs : InteriorCost p K d D) (hp : Coherent p)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (μ : Schedule) (N : ℕ) :
    stageScreen μ (p N) K d (2*D) :=
  LocalEntries.stage (hs.entries hp hd hD N) (by positivity) μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
