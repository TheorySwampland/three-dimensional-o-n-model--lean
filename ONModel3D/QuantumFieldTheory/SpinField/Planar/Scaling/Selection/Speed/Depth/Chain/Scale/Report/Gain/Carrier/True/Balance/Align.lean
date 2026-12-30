module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Disclosure

/-! The mixed log probabilities on a translated subregion are obtained
by restricting the record. This includes both entries of the ordering comparison. -/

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

variable {U : Type} [Fintype U] {W : Finset Site} {v z : Site}
    {p : Law (↥V → F)} {q : Law (↥W → F)} {K : F → Law C}

open MeasureTheory

theorem Image.restricted_mass {h : move z W ⊆ V} (hp : Image p q (crop h)) (K : F → Law C)
    (x : ↥V → F) (y : ↥V → C) (S : Finset Site) :
    restrictedMass p K x y (move z W) (move z S) =
      mixedMass q K (crop h x) (crop h y) S := by
  rw [restrictedMass,mixedMass,← hp.mean]
  refine congrArg p.mean (funext fun u => ?_)
  rw [prod_crop h]
  refine prod_congr rfl fun i _ => ?_
  change (if z+i.val ∈ move z S then (if u (atSite h i) = x (atSite h i) then 1 else 0)
    else (K (u (atSite h i))).mass (y (atSite h i))) = _
  simp only [mem_move,crop,Function.comp_apply]
  congr 2

theorem Schedule.translate_change (μ : Schedule) {R T : Finset Site → ℝ}
    (hv : v ∈ W) (z : Site) (h : ∀ S, R (move z S) = T S) :
    μ.change (move z W) (z+v) R = μ.change W v T := by
  unfold Schedule.change move
  rw [μ.translate hv z]
  refine congrArg (μ.mean W v) (funext fun S => ?_)
  have he := h (insert v S)
  simp only [move,map_insert,Equiv.toEmbedding_apply,Equiv.coe_addLeft] at he
  exact congrArg₂ (· - ·) (h S) he

theorem Schedule.translate_cross (μ ρ : Schedule) {R T : Finset Site → ℝ}
    {u : Site} (hu : u ∈ W) (hv : v ∈ W) (z : Site) (h : ∀ S, R (move z S) = T S) :
    μ.cross ρ (move z W) (z+u) (z+v) R = μ.cross ρ W u v T := by
  unfold Schedule.cross move
  rw [μ.translate hu z]
  refine congrArg (μ.mean W u) (funext fun S => ?_)
  rw [ρ.translate hv z]
  refine congrArg (ρ.mean W v) (funext fun U => ?_)
  have h₁ := h (S ∪ U)
  have h₂ := h (insert u (S ∪ U))
  have h₃ := h (insert v (S ∪ U))
  have h₄ := h (insert u (insert v (S ∪ U)))
  simp only [move,map_insert,map_union,Equiv.toEmbedding_apply,Equiv.coe_addLeft] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

private theorem page_agree {x y : ↥V → F × C} (K : F → Law C) (p : Law (↥V → F))
    (e : ∀ i : ↥V, i.val ∈ W → x i = y i) : page K V p x W = page K V p y W := by
  funext S
  unfold page restrictedMass
  refine congrArg log (congrArg p.mean (funext fun w => prod_congr rfl fun i hi => ?_))
  simp only [Function.comp_apply,e i (mem_filter.mp hi).2]

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem Track.agree (t : Track A r J b G) (p : Law (↥V → F)) {x y : ↥V → F × U}
    (e : ∀ i : ↥V, i.val ∈ W → x i = y i) : G V p x W = G V p y W := by
  induction t with
  | last K => exact page_agree K p e
  | next K _ ih =>
    rw [prepend,prepend]
    refine congrArg₂ (· + ·) (page_agree K p fun i hi => ?_) (ih _ fun i hi => ?_)
    · simp only [front,e i hi]
    simp only [Function.comp_apply,e i hi]

theorem Track.crop (t : Track A r J b G) {h : move z W ⊆ V} (hp : Image p q (crop h))
    (x : ↥V → F × U) (S : Finset Site) :
    G V p x (move z W) (move z S) = G W q (crop h x) W S := by
  induction t with
  | last K =>
    rw [page,page,hp.restricted_mass,restrictedMass_all]
    rfl
  | next K _ ih =>
    rw [prepend,prepend,Pi.add_apply,Pi.add_apply,page,page,hp.restricted_mass,
      restrictedMass_all,ih (hp.batch_crop K)]
    rfl

theorem Track.change_crop (t : Track A r J b G) {h : move z W ⊆ V} (hp : Image p q (Balance.crop h))
    (μ : Schedule) (hv : v ∈ W) (x : ↥V → F × U) :
    μ.change (move z W) (z+v) (G V p x (move z W)) =
      changeAt G μ q v (Balance.crop h x) :=
  μ.translate_change hv z (t.crop hp x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
