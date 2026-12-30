module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Transit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Group

/-! Identify the marginal tables along a route with
the scheduled block tables. The law of each word has an explicit
lower bound, and translation commutes with each private step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}

open Carrier.Balance (Marginals blockTable Coherent batch tape block_crop)
open Recovery.Layer.Band.Tree (combine grid group)
open Meet.Reading (event measurable_event)

variable [Fintype F] [Fintype C] [MeasurableSpace F] [MeasurableSpace C]

def Floor (P : Marginals F) (κ : ℝ) : Prop :=
  ∀ n x, κ^(box n).card ≤ (P n).mass x

structure Source (P : Marginals F) (p : Letters F) (κ : ℝ) : Prop where
  mass : ∀ n x, (P n).mass x = entries p (box n) x
  floor : Floor P κ
  coherent : Coherent P

def next (P : Marginals F) (K : F → Law C) : Marginals C :=
  fun n => (P n).bind (batch K)

def joint (P : Marginals F) (K : F → Law C) : Marginals (F × C) :=
  fun n => tape (P n) K

variable {P : Marginals F} {p : Letters F} {q : Letters C} {z : Letters (F × C)}
    {K : F → Law C} {ρ : ℝ}

omit [Fintype F] [MeasurableSpace F] [MeasurableSpace C] in
theorem batch_bound (hρ : 0 < ρ) (hK : ∀ x c, ρ ≤ (K x).mass c)
    (x : Word F n) (y : Word C n) :
    ρ^(box n).card ≤ (batch K x).mass y := by
  have h := prod_le_prod₀ (s := univ) (f := fun _ : ↥(box n) => ρ)
    (g := fun i => (K (x i)).mass (y i)) (fun _ _ => hρ.le) (fun i _ => hK _ _)
  rwa [prod_const,card_univ,Fintype.card_coe] at h

theorem Source.next (h : Source P p κ) (hl : Trace.Link K p z q)
    (hρ : 0 < ρ) (hK : ∀ x c, ρ ≤ (K x).mass c) : Source (next P K) q ρ := by
  constructor
  · intro n y
    rw [hl.output,Trace.outputTable,Shield.next,Law.bind_mass,Law.mean]
    exact sum_congr rfl fun x _ => by rw [h.mass]; rfl
  · exact fun n y => Law.bind_lower _ _ (fun x y => batch_bound hρ hK x y) y
  exact fun hx => (h.coherent hx).batch_crop K

theorem Source.joint (h : Source P p κ) (hl : Trace.Link K p z q)
    (hρ : 0 < ρ) (hK : ∀ x c, ρ ≤ (K x).mass c) :
    Source (joint P K) z (κ*ρ) := by
  constructor
  · intro n y
    rw [hl.both,Trace.together,← h.mass]
    rfl
  · intro n y
    rw [mul_pow]
    exact mul_le_mul (h.floor n _) (batch_bound hρ hK _ _) (pow_nonneg hρ.le _)
      ((P n).positive _).le
  exact fun hx => (h.coherent hx).tape_crop K

variable [MeasurableSingletonClass F]

theorem blocks (hp : Trace.Strict p) (hh : Homogeneous p) (hl : Lower p κ) (m : ℕ) :
    Source (blockTable p hp m) (p.map (Trace.cells m)) (κ^(box m).card) := by
  refine ⟨?_,?_,fun hx => block_crop hp hh hx m⟩
  · intro n x
    have hm : Measurable (Trace.cells (A := F) m) :=
      Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
    have he : Trace.cells m ⁻¹' event (box n) x =
        event (box (combine n m)) ((group F n m).symm x) := by
      ext w
      change group F n m ((box (combine n m)).restrict w) = x ↔
        (box (combine n m)).restrict w = (group F n m).symm x
      exact ((group F n m).eq_symm_apply).symm
    change _ = (p.toMeasure.map (Trace.cells m)).real (event (box n) x)
    rw [map_measureReal_apply hm (measurable_event _ _),he]
    rfl
  intro n x
  have hc := Fintype.card_congr (grid n m)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hc
  rw [← pow_mul,Nat.mul_comm,hc]
  exact hl.entries _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
