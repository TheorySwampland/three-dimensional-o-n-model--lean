module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Response

/-! The weighted arm and adjusted ladder table realize a two-sided
operator at the same rate in both recurrence equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow Network.Flow.Slot Filter
open scoped Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ a : ℝ} {η : Wide} (h : Room F u η γ) (p : Placement F u)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

def ordinary (a : ℝ) (v : ListTable κ) (r : E →L[ℝ] V) (x : E) (O : E →L[ℝ] ℝ) :
    Loop Empty κ where
  gram _ := atLevel 0 v
  memory _ := (∑' n, term F γ n) v
  step j _ := discount F γ j • atLevel (j+1) v
  source _ := Line.move 0 r ((a • h.positive) (Line.atom x))
  direct _ := Line.move 0 O ((1 + a • h.positive) (Line.atom x))
  output _ := (Line.move 0 O).comp ((a • h.positive).comp (Line.move 0 (p.column η)))
  edge j _ := O.comp ((a • h.advance j).comp (p.column η))

variable (a : ℝ) (v : ListTable κ) (r : Mass F u →L[ℝ] κ → ℝ) (x : Mass F u)
    (O : Mass F u →L[ℝ] ℝ)

theorem regular (hu : IsUnit (denominator F γ v)) : (ordinary h p a v r x O).Regular := by
  refine ⟨analyticAt_const,analyticAt_const,fun _ => analyticAt_const,analyticAt_const,
    analyticAt_const,analyticAt_const,fun _ => analyticAt_const,hu,?_,
    .of_forall fun _ => (positive_causal h a).splice O (p.column η)⟩
  have hs := (ContinuousLinearMap.apply ℝ (Transfer κ) v).hasSum
    (term_summable F h.radius.le h.small).hasSum
  refine .of_forall fun z => Causal.of_sum (hs.congr_fun fun j => ?_)
  change Line.move ((j:ℤ)+1) (discount F γ j • _) = term F γ j _
  rw [map_smul]
  rfl

theorem observed (ha : 0 < a) (n : ℕ) :
    (ordinary h p a v r x O).solution 0 n =
      (a*γ)^n * O (residual h p a v r n x) := by
  rw [coefficient,map_smul,smul_eq_mul,inv_pow,mul_inv_cancel_left₀
    (pow_ne_zero _ (mul_pos ha h.radius).ne')]
  have hh : (ordinary h p a v r x O).solution 0 =
      Line.move 0 O (kernel h p a v r (Line.atom x)) := by
    rw [apply_kernel,map_add]
    rfl
  rw [hh,Line.move_apply,sub_zero]

theorem split (ha : 0 < a) (hu : IsUnit (denominator F γ v))
    {z q : ℝ} {w : ℕ → V} {b : V} {y : ℕ → ℝ} (hz : 1 < z)
    (he : (ordinary h p a v r x O).Ordinary z w b y q) (n : ℕ) :
    y n = z^n * q + (a*γ)^n * O (residual h p a v r n x) := by
  rw [← observed h p a v r x O ha]
  refine real_split (regular h p a v r x O hu) hz ?_ ?_ he n
  · intro j hj
    change Line.move 0 r ((a • h.positive) (Line.atom x)) j = 0
    rw [Line.move_apply,sub_zero,(positive_causal h a).before x hj,map_zero]
  intro j hj
  change Line.move 0 O ((1 + a • h.positive) (Line.atom x)) j = 0
  rw [Line.move_apply,sub_zero,_root_.add_apply]
  change O (Line.atom x j + (a • h.positive) (Line.atom x) j) = _
  rw [(positive_causal h a).before x hj.le,Line.atom_apply,ite_eq_right hj.ne,
    zero_add,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
