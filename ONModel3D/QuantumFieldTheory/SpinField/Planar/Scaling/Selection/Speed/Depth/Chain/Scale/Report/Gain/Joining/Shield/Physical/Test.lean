module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Disclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Batch
import Mathlib.Tactic.NormNum

/-! At a graded parent, remove the affected prices and apply the
single-box stopped estimate. The remaining cost is exactly the
finite test against the original private rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open Layer (Spot Sensor)

variable {s : List (History.Stage (Word B m × U))} {q : Spot L s.length}
    {σ : Sensor L} {c a ε : ℝ} {l : ℕ}

def fields (σ : Sensor L) (b : U → B) (s : List (History.Stage (Word B m × U)))
    (q : Spot L s.length) (x : L.State B U) :=
  (((q.known σ b s).represent.choose x,stopped q.middle b x),
    (acquired σ b s q).represent.choose x)

def baseline (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (p : PricesAt B m Z) (k : ℕ)
    (σ : Sensor L) (s : List (History.Stage (Word B m × U))) (q : Spot L s.length) :=
  Trace.cost univ (atom ((restore r ∅ ρ.kernel).restart t p k hν).base (fields σ b s q))
    Prod.fst Prod.snd Prod.fst

theorem test {I : Type} {J₀ : Finset I} {F : Slice L J₀} {i : I}
    (hi : i ∈ J₀) (hq : q.Above (F.cut i)) (hm : F.marks i = q.tree)
    (h : Protected F k D) (hr : Small ρ r F.after c) (hc : 0 ≤ c)
    (hw : ∀ z ∈ D, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hp : 0 ≤ C) (hx : 0 ≤ χ) (hd : 0 ≤ δ)
    (he : estimate hν t r (restore r F.after ρ.kernel) p k D F.bottom δ χ)
    (ht : baseline hν t r p k σ s q ≤ a)
    (hs : a + 4*(2*(exp (c*F.after.card)-1)) + 4*(2*(exp (C*D.card)-1+δ)) ≤ 2*ε) :
    (∫ x, (q.probe σ b s (r.restart t p k hν).weight).first x
      ∂(r.restart t p k hν).weight.law) ≤ ε := by
  let w := (r.restart t p k hν).weight
  have h₀ : reads b (F.marks i) (F.cut i) (fields σ b s q) := by
    rw [hm]
    exact report_read hq w
  have hv := F.reads_one (f := fun _ => fields σ b s q) hi h₀
  let H := transfer (f := fields σ b s q) h.cut (shared_restore ρ.kernel)
    h.covers hv hp hw hd he
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine le_trans ?_ hs
  exact first (R := q.probe σ b s w) (H := (q.known σ b s).represent.choose)
    (W := stopped q.middle b) (F := (acquired σ b s q).represent.choose)
    hr hc hx rfl (known_record hq w) rfl (obtained hq) H ht

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
