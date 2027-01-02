module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry
import Mathlib.Tactic.Ring

/-! Place the entire exterior and the charged singleton in one chart.
After conversion the leg can be tagged at any of its allowed units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

open Spherical.Projection
open Spherical.Projection.Registration
open Network.Flow.Mark (moment word)
open Letter.Period.Magnetic.Short (locations)
open Letter.Period.Magnetic.Short.Free (join_location)

variable {O : Graph} {r' : ℝ} {i : Fin 2} {y : Point 2}

theorem joint_word (g O : Graph) (z : Atlas.Space) :
    word ℝ ((Patch.union g O).place z) = word ℝ (O.place z) * word ℝ (g.place z) := by
  let t := Patch.pair g O
  have he : word ℝ ((pool t).place z) = ∏ j, word ℝ ((t j).place z) := by
    change (∏ i : Fin (pool t).word.1, Mark.token ℝ
      (Mixed.item ((pool t).pole i) z ((pool t).word.2 i)).pin) = _
    rw [← Equiv.prod_comp (Registration.position t),Fintype.prod_sigma]
    refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
    rw [pool_item,pool_pole]
    rfl
  change word ℝ ((pool t).place z) = _
  rw [he,Fintype.prod_bool]
  rfl

theorem plain_union (hg : Plain g.word) (hO : Plain O.word) :
    Plain (Patch.union g O).word := by
  intro k
  obtain ⟨⟨j,k⟩,rfl⟩ := (Registration.position (Patch.pair g O)).surjective k
  simp only [Patch.union,pool_item]
  cases j
  · exact hg _
  exact hO _

theorem charged (w : Flow.Family) (u : Point 2) (i : Fin 2) (t : Spacing) :
    p.L (word ℝ w * Mark.token ℝ (u,t,i)) =
      t.val^p.δ * p.L (word ℝ w * Mark.token ℝ (u,Frame.unit.2,i)) := by
  have hg (a : Spacing) :
      p.L (word ℝ w * Mark.token ℝ (u,a,i)) =
        if Function.Injective (Fin.append (locations w) (fun _ : Fin 1 => u)) then
          Mobius.Table.value p.K (Mark.encode p.δ (word ℝ w) *
            Flow.fieldAt p.δ (u,a,i)) else 0 := by
    have h := Grade.law_moment p.K p.δ (Flow.join w (leaf ((u,a),i)))
    rw [moment,join_location,Mark.word_join,Mark.word_leaf,
      map_mul (Mark.encode p.δ),Mark.encode_token] at h
    exact h
  rw [hg,hg]
  split
  · simp only [Flow.fieldAt,show Frame.unit.2.val = 1 from rfl,Real.one_rpow,one_smul,
      mul_smul_comm,map_smul,smul_eq_mul]
  exact (mul_zero _).symm

theorem scaled (hf : Fit F) (hO : Plain O.word)
    (z : Atlas.Space) (i : Fin 2) (y : Point 2) :
    conversion p.δ (tick M r) y * (Patch.union (one M r i y) O).value z b p.L p.D F =
      conversion p.δ (tick M r') y * (Patch.union (one M r' i y) O).value z b p.L p.D F := by
  let u := Atlas.change (embed y) z 0
  let d := Mixed.scale (embed y) z 0
  have hd (s : ℝ) :
      (Patch.union (one M s i y) O).value z b p.L p.D F =
        (d * tick M s).val^p.δ *
          p.L (word ℝ (O.place z) * Mark.token ℝ (u,Frame.unit.2,i)) := by
    have hp : Plain (one M s i y).word := fun _ => rfl
    rw [Graph.plain _ z b p.L p.D hf (Graph.preserves _ _ (plain_union hp hO)),joint_word]
    have he : word ℝ ((one M s i y).place z) = Mark.token ℝ (u,d*tick M s,i) := by
      change (∏ _ : Fin 1, Mark.token ℝ (u,d*tick M s,i)) = _
      rw [Fintype.prod_unique]
    rw [he,charged]
  have he (q : Spacing) : conversion p.δ q y * (d*q).val^p.δ =
      Atlas.unit (y-origin)^p.δ * d.val^p.δ := by
    change (Atlas.unit (y-origin)/q.val)^p.δ * (d.val*q.val)^p.δ = _
    rw [Real.div_rpow (unit_pos _).le q.property.le,Real.mul_rpow d.property.le q.property.le,
      mul_comm (d.val ^ p.δ),← mul_assoc,div_mul_cancel₀ _
        (Real.rpow_pos_of_pos q.property _).ne']
  rw [hd,hd,← mul_assoc,← mul_assoc,he,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
