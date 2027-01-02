module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Panel

/-! The full magnetic response is the leading private report plus one conditional covariance for each gate. No independent copy of the remaining legs enters this identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Finset PowerSeries WordJet TreeJet Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Fold.Density (hole)
open Fold.Density.Still (gate)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {K : Channel (width m) A} {Y : Signal.Mark → ℕ × Finset Site}
    {p : List Signal.Mark} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (h : Survey.sites K Y p ⊆ S) (mark : Fin 2 → A → ℝ) (x : X)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (y : X)

local notation "Q₀" => TreeJet.table hb S x
local notation "G₀" => Profile.test U s (-(j:ℤ))
local notation "T₀" => Survey.panel K Y mark p
local notation "Z₀" => Relay.center Q₀ (V x y ∘ crop hv)

open Condition (predicted others)
local notation "M₀" => signal h mark U s j x
local notation "R₀" => Density.Still.gate h

theorem all_gates :
    Density.Still.channel h = Kernel.independent (Density.Still.gate h) := rfl

include hc in
theorem projected_product (E : Finset (Index p)) :
    report (Density.Still.channel h) (fun o => ∏ i ∈ E, (T₀).leg G₀ o i x) =
      ∏ i ∈ E, predicted Q₀ R₀ M₀ i := by
  rw [all_gates]
  simp only [leg_prediction hb hc h mark x]
  exact subset_report R₀ (fun i => Condition.forecast Q₀ (R₀ i) (M₀ i)) E

include hc in
theorem projected_series :
    (T₀).series G₀ x = (Q₀).law (∏ i, predicted Q₀ R₀ M₀ i) := by
  rw [ambient_series hb hc x h mark]
  exact congrArg (Q₀).law (projected_product hb hc h mark x univ)

theorem omitted (i : Index p) :
    (T₀).legs.erase i = (univ : Finset (Index p)).erase i := by
  have hd : (inferInstance : DecidableEq (T₀).I) =
      (inferInstance : DecidableEq (Index p)) := Subsingleton.elim ..
  exact congrArg (fun d : DecidableEq (Index p) => @Finset.erase _ d univ i) hd

include hc in
theorem projected_term (i : Index p) :
    (∑ o ∈ (T₀).atoms, G₀ ((T₀).joint o) x *
      (vary T₀ G₀ x (hole U s j V x y c) o i *
        ∏ b ∈ (T₀).legs.erase i, (T₀).leg G₀ o b x)) =
      Condition.term Q₀ R₀ M₀ Z₀ i := by
  refine (report_word hb hc x h (fun o => vary T₀ G₀ x (hole U s j V x y c) o i *
    ∏ b ∈ (T₀).legs.erase i, (T₀).leg G₀ o b x)).trans ?_
  refine congrArg (Q₀).law ?_
  rw [all_gates]
  refine Eq.trans (congrArg (report (Kernel.independent R₀)) (funext fun o => ?_))
    (change_report R₀ (fun i => Condition.forecast Q₀ (R₀ i) (M₀ i)) i
      (Condition.variation Q₀ (R₀ i) (M₀ i) Z₀))
  exact congrArg₂ (· * ·) (vary_prediction hb hc h mark x hv V y o i)
    (prod_congr (omitted (K := K) (Y := Y) mark i)
      fun b _ => leg_prediction hb hc h mark x o b)

include hc in
set_option maxHeartbeats 1400000 in
theorem projected_response :
    magnetic T₀ U s j V x y c = Condition.response Q₀ R₀ M₀ Z₀ := by
  rw [magnetic,raw,sum_add_distrib,Condition.response]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [ambient_joint hb hc x h hv V y mark]
    exact congrArg (fun F => (Q₀).law (F * Z₀)) (projected_product hb hc h mark x univ)
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => projected_term hb hc h mark x hv V y i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
