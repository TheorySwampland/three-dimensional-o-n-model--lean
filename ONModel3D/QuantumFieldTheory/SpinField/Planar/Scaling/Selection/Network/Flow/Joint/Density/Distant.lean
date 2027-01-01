module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Crest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Distant

/-! Separate the exterior term, its vacuum subtraction, and its matrix feedback. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (ha : Room.Ample F N F.bound) (hf : Fit F)

local notation "R₀" => Separated.Quotient D M
local notation "Z₀" => word D M π o u x

open Flow.Frame (wrap measurable_wrap shellsOnly measurable_shellsOnly)

variable (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    (X : F.Quantity o (Fin F.ends.count × Fin r)) (hX : X.weight = Weight.one)
    (p : Hulled)

local notation "A₀" => F.exterior N E he (F.flat o) rfl wrap measurable_wrap Prod.snd measurable_snd 0 F.hulled
local notation "B₀" => F.exterior N E he (F.flat o) rfl shellsOnly measurable_shellsOnly Prod.snd measurable_snd 0 Weight.one
local notation "V₀" => F.distantTerm N E he X hX

include hx h₀ ha

theorem distant_main :
    result D M π T u x (V₀ none) p = result D M π T u x A₀ p := by
  rw [Frame.distantTerm,← one_smul ℝ (result D M π T u x A₀ p)]
  apply result_scale D M π T hx h₀
  intro i V
  exact paid V _ _ _ _ _ (Room.same_weight (F.hulledRow r)
    (m := fun _ => 1) (p := (p,i)) (abs_one.trans_le ha.bounds.one))

theorem distant_vacuum :
    result D M π T u x (V₀ (some none)) p =
      -(Z₀ p.1 * result D M π T u x B₀ p) := by
  rw [Frame.distantTerm,← neg_one_smul ℝ (Z₀ p.1 * result D M π T u x B₀ p)]
  apply result_product D M π T hx h₀ _ _ _ _ _ (Mark.datum_analytic o u hx p.1)
  intro i z
  exact paid (chart o u x z) _ _ _ _ (p,i)
    (ha.drop p.1 p.2 (show |(-1:ℝ)| ≤ 1 by norm_num))

theorem distant_edge (b : Fin F.ends.count) :
    result D M π T u x (V₀ (some (some b))) p =
      π (read o u x D M (F.swing o b) p) * result D M π T u x X b := by
  rw [Frame.distantTerm,← one_smul ℝ (π _ * result D M π T u x X b)]
  apply result_product D M π T hx h₀ _ _ _ _ _ (analytic o u hx h₀ (F.swing o b) p)
  intro i z
  exact paid (chart o u x z) _ _ _ _ _ (Room.same_weight (F.hulledRow r)
    (m := fun _ => 1) (p := (p,i)) (abs_one.trans_le ha.bounds.one))

theorem distant :
    result D M π T u x (F.distant N E he X hX) p =
      result D M π T u x A₀ p - Z₀ p.1 * result D M π T u x B₀ p +
        ∑ b, π (read o u x D M (F.swing o b) p) * result D M π T u x X b := by
  rw [Frame.distant,result_sum D M π T hx h₀,Fintype.sum_option,Fintype.sum_option,
    distant_main D M π T hx h₀ ha,distant_vacuum D M π T hx h₀ ha,sub_eq_add_neg,add_assoc]
  simp only [distant_edge D M π T hx h₀ ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
