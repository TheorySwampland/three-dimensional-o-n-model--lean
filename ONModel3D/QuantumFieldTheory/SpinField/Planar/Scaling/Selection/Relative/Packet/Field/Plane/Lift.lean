module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Shift

/-! Spatial and cubic covariance of the lifted observables.
The exact finite relabellings pass through the regular box limit
by the contraction and measure-preserving field actions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Meet.Restart.Layer (translate shiftMap shiftMap_apply translate_expand)
open Meet.Restart.Tagged.Omit (transform)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open LocalTest (regular)
open StatisticalMechanics

private theorem through_boxes (x : regular v.fixed) (L : Hilbert v.q →L[ℝ] Hilbert v.q)
    {T : Field 2 → Field 2} (ht : MeasurePreserving T (normalizedLaw Q).toMeasure
      (normalizedLaw Q).toMeasure)
    (h : ∀ (n : ℕ) (f : (↥(box n) → A) → ℝ),
      lift v (L ((Hilbert.tests v.q).expand (box n) f)) =ᵐ[(normalizedLaw Q).toMeasure]
        mean v.W n f ∘ T) :
    lift v (L x.val) =ᵐ[(normalizedLaw Q).toMeasure] (lift v x.val) ∘ T := by
  let P : Radial.Ambient Q →ₗᵢ[ℝ] Radial.Ambient Q := Lp.compMeasurePreservingₗᵢ ℝ T ht
  have hx := x.property.1.1
  have ha := ((lift v).continuous.comp L.continuous).continuousAt.tendsto.comp hx
  have hb := (P.continuous.comp (lift v).continuous).continuousAt.tendsto.comp hx
  have he : lift v (L x.val) = P (lift v x.val) := by
    refine tendsto_nhds_unique ha (hb.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    dsimp only [Function.comp_apply]
    rw [Sample.localize_apply,Sample.projection]
    let a := fun y => (source v.fixed).average (box j) y x.val
    change P (lift v ((Hilbert.tests v.q).expand (box j) a)) =
      lift v (L ((Hilbert.tests v.q).expand (box j) a))
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ ht).trans
      ((ht.quasiMeasurePreserving.ae_eq_comp (lift_expand v j a)).trans (h j a).symm)
  rw [he]
  exact Lp.coeFn_compMeasurePreserving _ ht

theorem lift_onTest (g : Group3) (x : regular v.fixed) :
    lift v (v.U.onTest v.fixed g x).val =ᵐ[(normalizedLaw Q).toMeasure]
      (lift v x.val) ∘ transform g := by
  rw [v.U.onTest_apply]
  refine through_boxes v x _ (transform_ae v.system.normalized v.orthogonal g) ?_
  intro n f
  rw [v.U.operator_expand]
  refine (lift_expand v n _).trans ?_
  have ht := v.equivariant.pattern v.U v.sites (fun _ => rfl)
  filter_upwards [ht] with ω hω
  let e : Equiv.Perm (↥(box n) → A) :=
    ⟨v.U.pattern g n,v.U.pattern g⁻¹ n,
      fun y => by simpa only [inv_inv] using v.U.pattern_inv g⁻¹ n y,v.U.pattern_inv g n⟩
  exact Fintype.sum_equiv e _ _ fun y => congrArg (f (v.U.pattern g n y) * ·) (hω g n y).symm

theorem lift_shift (i : Site) (x : regular v.fixed) :
    lift v (shiftMap v.fixed v.homogeneous i x).val =ᵐ[(normalizedLaw Q).toMeasure]
      (lift v x.val) ∘ Annulus.move (embed i) := by
  rw [shiftMap_apply]
  refine through_boxes v x _ (Annulus.move_preserving v.system.normalized (embed i)) ?_
  intro n f
  obtain ⟨k,hk⟩ := exists_nat_gt ‖i‖
  have hs : StatisticalMechanics.move i (box n) ⊆ box (n+k) := by
    intro j hj
    rw [mem_move_box] at hj
    rw [Critical.mem_box_norm,Nat.cast_add]
    have he := norm_add_le (j-i) i
    rw [sub_add_cancel] at he
    exact he.trans (add_le_add hj hk.le)
  rw [translate_expand,Tests.expand_refine _ hs]
  refine (lift_expand v (n+k) _).trans (.of_forall fun ω => ?_)
  exact (mean_shift v.W i hs (f := f) (fun _ => rfl) ω).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
