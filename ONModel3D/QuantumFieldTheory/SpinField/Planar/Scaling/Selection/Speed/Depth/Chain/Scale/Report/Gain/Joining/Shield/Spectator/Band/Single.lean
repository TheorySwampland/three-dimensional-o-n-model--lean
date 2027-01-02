module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Reserve

/-! Price the genuine single-site insertion and forget its internal choice of leg or volume. The extra width of a passive letter pays its one diagram-size factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Precision.Seed (Bare)
open Acceleration.Start (Channel damp_loss measurable_damp factor factor_one
  drop drop_bound includeCell includeCell_bound)
variable {η : Wide} {B K L : ℝ} {x y : ℝ → Space F v r {i}}

def enlarge (F : Frame κ) (r : ℝ) (i : Site) (hv : v ≤ u) :
    Fiber F v r {i} → Fiber F u r {i} :=
  fun w => ⟨w.val,w.property.enlarge hv (Finset.Subset.refl _)⟩

variable (D : Bare F u r {i} η θ B) (hw : θ.val < χ.val) (hv : v ≤ u)

def localRow (j : ℕ) : Channel (Fiber F v r {i}) (Site × Fiber F u r {i})
    (factor B (χ.val-θ.val)^(j+1)) where
  run w := damp F (χ.val-θ.val) w.val • D.run θ j (enlarge F r i hv w)
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact ((measurable_damp _ _).comp measurable_subtypeVal).mul
      ((D.test θ j f).comp measurable_subtypeVal.subtype_mk)
  nonneg := pow_nonneg (zero_le_one.trans (factor_one D.one (sub_pos.mpr hw))) _
  cost w := by
    have hp : 0 ≤ damp F (χ.val-θ.val) w.val := (Real.exp_pos _).le
    rw [norm_smul_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (D.cost _ D.room.le le_rfl _ _) hp).trans ?_
    simpa only [Nat.cast_one,div_one,one_mul,enlarge] using!
      damp_loss D.one (sub_pos.mpr hw) Nat.one_pos
        (Finset.card_singleton i).le F w.val j

def localStep (j : ℕ) : Space F v r {i} →L[ℝ] Space F u r {i} :=
  (N.reindex Prod.snd measurable_snd).comp (localRow D hw hv j).push

theorem localStep_norm (j : ℕ) : ‖localStep D hw hv j‖ ≤ factor B (χ.val-θ.val)^(j+1) :=
  ((N.reindex Prod.snd measurable_snd).opNorm_comp_le (localRow D hw hv j).push).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (N.norm_reindex_le ..)).trans (localRow D hw hv j).bound)

theorem localStep_point (j : ℕ) (w : Fiber F v r {i}) :
    localStep D hw hv j (Acceleration.Support.point χ w) =
      Slot.price F θ.val w.val • N.reindex Prod.snd measurable_snd
        (D.run θ j (enlarge F r i hv w)) := by
  rw [localStep,Acceleration.Support.point,ContinuousLinearMap.comp_apply,map_smul,
    Channel.push_dirac]
  change N.reindex Prod.snd measurable_snd (_ • damp F (χ.val-θ.val) w.val • _) = _
  rw [smul_smul,price_damp,sub_sub_cancel,map_smul]

theorem localStep_eval (j : ℕ) (m : Space F v r {i}) (f : Table.Map (Fiber F u r {i})) :
    N.eval _ (localStep D hw hv j m) f =
      N.eval _ m ((localRow D hw hv j).testTable (N.pre Prod.snd measurable_snd f)) := by
  rw [localStep,ContinuousLinearMap.comp_apply,N.eval_reindex,Channel.push_eval]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
