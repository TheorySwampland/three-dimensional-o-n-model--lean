module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Speed

/-! Two concentric applications of the scalar mean value estimate
give the quadratic translation error in radial norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress Stress.Insertion.Radial
open Selection.Letter.Packet.Field.Radial
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
    {R r a b c : Spacing} (ha : Insertion.Radial.Regular a.val)
    (i : Fin 3) {t h : ℝ}

theorem moved_inside (ht : 0 ≤ t) (hr : b.val + t ≤ r.val) (X : interior Q 0 b) :
    shift s (t • QFTInfra.CFT.axis i) X.val ∈ interior Q 0 r := by
  have he : radius (QFTInfra.CFT.axis (d := 2) i) = 1 := by
    simp [QFTInfra.CFT.axis,radius,Pi.single_apply]
  refine shift_ball s ?_ X.property
  rwa [Geometry.interaction_radius,Geometry.radius_smul ht,he,mul_one]

theorem lipschitz (hr : r.val = R.val * a.val) (X : interior Q 0 b)
    (hh : 0 ≤ h) (hb : b.val + h ≤ r.val) :
    ‖read s R (shift s (h • QFTInfra.CFT.axis i) X.val) - read s R X.val‖ ≤
      ‖speed (Q := Q) (Δ := Δ) R ha i‖ * ‖X‖ * h := by
  let F (t : ℝ) := read s R (shift s (t • QFTInfra.CFT.axis i) X.val)
  let D (t : ℝ) := speed (Q := Q) (Δ := Δ) R ha i
    (read s r (shift s (t • QFTInfra.CFT.axis i) X.val))
  have hi (t) (ht : t ∈ Set.Icc (0:ℝ) h) :
      shift s (t • QFTInfra.CFT.axis i) X.val ∈ interior Q 0 r :=
    moved_inside s i ht.1 ((add_le_add_right ht.2 _).trans hb) X
  have hz : F 0 = read s R X.val := by simp [F,shift_zero]
  rw [← hz]
  refine weak_bound (F := F) (D := D) hh (fun t ht => speed_at s R ha i hr X.val t (hi t ht)) ?_
  intro t ht
  refine ((speed (Q := Q) (Δ := Δ) R ha i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  let Y : interior Q 0 r := ⟨_,hi t ht⟩
  change ‖read s r Y.val‖ ≤ ‖X‖
  rw [read_ball]
  exact (inward_norm s 0 r Y).trans_eq ((shift s _).norm_map X.val)

theorem slope (hr : r.val = R.val * a.val) (hc : c.val = r.val * a.val)
    (X : interior Q 0 b) (hh : 0 ≤ h) (hb : b.val + h ≤ c.val) :
    ‖read s R (shift s (h • QFTInfra.CFT.axis i) X.val - X.val) -
        h • speed (Q := Q) (Δ := Δ) R ha i (read s r X.val)‖ ≤
      ‖speed (Q := Q) (Δ := Δ) R ha i‖ * ‖speed (Q := Q) (Δ := Δ) r ha i‖ * ‖X‖ * h^2 := by
  let Y (t : ℝ) := shift s (t • QFTInfra.CFT.axis i) X.val
  let F (t : ℝ) := read s R (Y t)
  let D (t : ℝ) := speed (Q := Q) (Δ := Δ) R ha i (read s r (Y t))
  have he : c.val ≤ r.val := hc.trans_le (mul_le_of_le_one_right r.property.le ha.radius.2)
  have hz : Y 0 = X.val := by simp [Y,shift_zero]
  have hd (t) (ht : t ∈ Set.Icc (0:ℝ) h) :=
    speed_at s R ha i hr X.val t
      (moved_inside s i ht.1 (((add_le_add_right ht.2 _).trans hb).trans he) X)
  have hm (t) (ht : t ∈ Set.Icc (0:ℝ) h) : ‖D t - D 0‖ ≤
      ‖speed (Q := Q) (Δ := Δ) R ha i‖ * (‖speed (Q := Q) (Δ := Δ) r ha i‖ * ‖X‖ * h) := by
    rw [show D t - D 0 = _ from (map_sub (speed (Q := Q) (Δ := Δ) R ha i)
      (read s r (Y t)) (read s r (Y 0))).symm,hz]
    refine ((speed (Q := Q) (Δ := Δ) R ha i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (lipschitz s ha i hc X ht.1 ((add_le_add_right ht.2 _).trans hb)).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hw := weak_error (F := F) (D := D) hh hd hm
  unfold F D at hw
  rw [hz] at hw
  rw [map_sub]
  exact hw.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
