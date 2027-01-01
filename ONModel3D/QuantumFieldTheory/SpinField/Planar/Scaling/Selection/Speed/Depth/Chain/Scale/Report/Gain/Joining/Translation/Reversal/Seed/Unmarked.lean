module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Polarize

/-! Test every product of admissible prices using the common real marginal. Its restriction to the designated zone is the original unmarked word law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset MeasureTheory Reference Carrier Critical Network Network.Flow
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt)
open scoped Classical Topology
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (a : Balance.Track B ρ J b G) (K : Rules B m) (hl : L.Separate)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L.grow (k+1)).nodes)

    (hv : T.zone ⊆ L.leaf)
local notation "M₀" => L.grow (k+1)
open Experiment.Reading (regroup)
open Shield.Zoom (signedMass signed_trial)
variable (hm : Marginal L k ρ.kernel (entries ((regroup P m).draw μ) (L.grow (k+1)).leaf)
      (fun z => mixed ρ.kernel K k z.val)
      (entries T.base L.leaf) (fun z => topRule ρ.kernel K z.val))

include hv hm a hl in
theorem test_prices (p : Experiment.PricesAt B m T.zone) :
    (∑ w, signedMass (daughters P a (L.grow_separate hl _) hz) μ T.zone 1 w *
      ∏ i, p.factor i (w i)) = ∑ w, entries T.base T.zone w * ∏ i, p.factor i (w i) := by
  let f := fun w : ↥T.zone → Word B m => ∏ i, p.factor i (w i)
  let q := fun w : ↥L.leaf → Word B m => f (fun i => w ⟨i.val,hv i.property⟩)
  have hs : (∑ w, entries T.base L.leaf w * q w) = ∑ w, entries T.base T.zone w * f w := by
    let d := fun w : Site → Word B m => f (T.zone.restrict w)
    exact (expect_word (V := L.leaf) (F := q) (f := d) (fun _ => rfl) T.base).symm.trans
      (expect_word (V := T.zone) (F := f) (f := d) (fun _ => rfl) T.base)
  let hz' : ∀ z ∈ T.zone, (k+1,z) ∈ (M₀).nodes := fun z h => hz z (hv h)
  refine Eq.trans ?_ ((hm (q ∘ root)).1.trans ((exposed_root ρ.kernel K _ _).trans hs))
  change _ = value (L := M₀) _ _ (cost p hz')
  rw [partition P μ (t := a) (K := K) (p := p) (hz := hz') (L.grow_separate hl _),
    ← signed_trial (daughters P a (L.grow_separate hl _) hz) (μ := μ) (V := T.zone)
      (v := 1) (integrable_const _) (fun w => ∏ i, p.factor i (w i))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Pi.one_apply,mul_one]
  rw [Law.array_factor]
  refine prod_congr rfl fun i _ => ?_
  rw [factor_word P a (L.grow_separate hl _) hz']
  simp only [daughters,priceRow,dite_eq_left i.property,dite_eq_left (hv i.property)]

include hv hm in
theorem trialLaw_one (A : Finset (M₀).Index) :
    trialLaw P μ a hz T hl A (fun _ => 1) = entries T.base T.zone := by
  have he : fieldTest P ρ.kernel A (fun _ => 1) = 1 := funext fun ω => Law.mean_const _ _
  rw [trialLaw,he]
  exact price_ext (test_prices P μ a K hl hz hv hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
