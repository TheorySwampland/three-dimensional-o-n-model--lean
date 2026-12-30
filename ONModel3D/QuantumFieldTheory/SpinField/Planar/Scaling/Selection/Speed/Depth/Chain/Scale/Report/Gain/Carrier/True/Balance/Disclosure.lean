module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Factor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Disclose intermediate letters in any common schedule. The difference
of the two charges at one site has quadratic conditional mean, even
when one input is a stationary law with no underlying spin sensor. -/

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

open MeasureTheory

variable {U : Type} [Fintype U]

def maskDiff (G : Book F U) (p q : Law (↥V → F)) (S T : Finset Site) (x : ↥V → F × U) :=
  (G V p x V S - G V p x V T) - (G V q x V S - G V q x V T)

def changeAt (G : Book F U) (μ : Schedule) (p : Law (↥V → F)) (v : Site) (x : ↥V → F × U) :=
  μ.change V v (G V p x V)

omit [Fintype U] in
theorem change_diff (G : Book F U) (μ : Schedule) (p q : Law (↥V → F))
    (v : Site) (x : ↥V → F × U) :
    changeAt G μ p v x - changeAt G μ q v x =
      μ.mean V v (fun S => maskDiff G p q S (insert v S) x) := by
  rw [changeAt,changeAt,Schedule.change,Schedule.change,← map_sub]
  rfl

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem Track.factors (t : Track A r K b G) (p q : Law (↥V → F)) (S T : Finset Site) :
    Factors (tape p K) (tape q K) (lastWord b) r.length (maskDiff G p q S T) := by
  induction t with
  | last K =>
    have h (f u) : (K f).mass u = (K f).mass (id u) * (fun _ => (1:ℝ)) u := (mul_one _).symm
    refine Factors.one (keep_sees S id) (keep_sees T id) fun x => ?_
    rw [keep_score (a := id) (r := fun _ => 1) h,keep_score (a := id) (r := fun _ => 1) h]
    simp only [maskDiff,page,restrictedMass_all,Function.id_comp]
    ring
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ J r K b G _ ih =>
    have h (f : F) (u : C × U) : (extendBy J K f).mass u =
        (J f).mass (Prod.fst u) * (fun z : C × U => (K z.1).mass z.2) u := rfl
    have ht := (ih (p.bind (batch J)) (q.bind (batch J))).pull
      (tail_image p J K) (tail_image q J K)
    refine ht.cons (keep_sees S (b ∘ Prod.snd)) (keep_sees T (b ∘ Prod.snd)) fun x => ?_
    rw [keep_score (a := Prod.fst) (r := fun z => (K z.1).mass z.2) h,
      keep_score (a := Prod.fst) (r := fun z => (K z.1).mass z.2) h]
    simp only [maskDiff,prepend,Pi.add_apply,page,restrictedMass_all,Function.comp_apply]
    have h₁ : Prod.fst ∘ front x = Prod.fst ∘ x := rfl
    have h₂ : Prod.snd ∘ front x = Prod.fst ∘ Prod.snd ∘ x := rfl
    rw [h₁,h₂]
    ring

theorem Track.drift (t : Track A r K b G) (μ : Schedule) {p q : Law (↥V → F)}
    {v : Site} {k : ℕ} {B d : ℝ} (hv : v ∈ V) (hc : Close p q k B d) (hk : 0 < k) :
    Moment (tape p K) k (r.length * (4 * charge B d))
      (expect (tape p K) (lastWord b) (fun x => changeAt G μ p v x - changeAt G μ q v x)) := by
  let F' := fun S => maskDiff G p q S (insert v S)
  have he : expect (tape p K) (lastWord b) (fun x => changeAt G μ p v x - changeAt G μ q v x) =
      fun x => μ.mean V v (fun S => expect (tape p K) (lastWord b) (F' S) x) := by
    simp only [change_diff]
    exact funext (μ.expectation hv (tape p K) (lastWord b) F')
  rw [he]
  refine μ.moment hv (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (charge_nonneg ..)))
    (fun S => expect (tape p K) (lastWord b) (F' S)) fun S _ => ?_
  exact (t.factors p q S (insert v S)).drift (hc.tape K) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
