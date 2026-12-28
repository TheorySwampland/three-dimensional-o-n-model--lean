module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Face
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Torus
public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Result

/-! Tiling the transverse torus by disjoint copies of a free square.
The planar comparison is applied to the ratio of partition functions
before taking logarithms. Thus adding the missing seam bonds costs no
surface error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Tile

open StatisticalMechanics NonGaussian Threshold
open MeasureTheory Filter LeeYang FixedCenter.Large
open FixedCenter.Large.Cylinder (total twisted twisted_pos integral_reindex)
open Susceptibility.Ray (axes tilt)

variable {V V' E E' : Type} [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
  {u v : E → V} {u' v' : E' → V'} {J : E → ℝ} {a : E → ℝ} {a' : E' → ℝ}

def value (u v : E → V) (J a : E → ℝ) : ℝ :=
  Real.log (twisted (N := 2) 0 1 u v J a) - Real.log (twisted (N := 2) 0 1 u v J 0)

theorem value_eq (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    value u v J a = Real.log (tilt u v J 0 a) := by
  have h := Susceptibility.Ray.spun_eq u v hJ (w := 0) (fun _ => le_rfl) a
  have h₀ : Stiffness.Slab.act (N := 2) 0 u v J 0 = LayerBridge.Capacity.exchange u v J := by
    funext σ
    simp [Stiffness.Slab.act, projection]
  rw [h₀, Stiffness.Spectator.spun, ← Cylinder.twisted_zero 0 1] at h
  have he : twisted (N := 2) 0 1 u v J a =
      twisted (N := 2) 0 1 u v J 0 * tilt u v J 0 a := by
    refine Eq.trans ?_ h
    simp only [twisted, Cylinder.total_eq, Complex.exp_add, Complex.ofReal_exp]
  have hZ := twisted_pos axes u v hJ 0
  rw [value, ← Real.log_div (twisted_pos axes u v hJ a).ne' hZ.ne', he,
    mul_div_cancel_left₀ _ hZ.ne']

theorem twisted_image (e : V ≃ V') (ι : E → E') [DecidablePred (· ∈ Set.range ι)]
    (hι : Function.Injective ι) (hu : ∀ l, u' (ι l) = e (u l)) (hv : ∀ l, v' (ι l) = e (v l))
    (ha : ∀ l, a' (ι l) = a l) :
    twisted (N := 2) 0 1 u' v' (fun l => if l ∈ Set.range ι then betaChi else 0) a' =
      twisted (N := 2) 0 1 u v (fun _ => betaChi) a := by
  rw [twisted, twisted, ← integral_reindex e]
  refine congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_))
  refine congrArg Complex.exp (Fintype.sum_of_injective ι hι _ _ ?_ ?_).symm
  · intro l hl
    simp [hl]
  · intro l
    simp only [ite_eq_left (Set.mem_range_self l), hu, hv, ha, Function.comp_apply]

theorem compare (e : V ≃ V') (ι : E → E') (hι : Function.Injective ι)
    (hu : ∀ l, u' (ι l) = e (u l)) (hv : ∀ l, v' (ι l) = e (v l))
    (ha : ∀ l, a' (ι l) = a l) :
    value u v (fun _ => betaChi) a ≤ value u' v' (fun _ => betaChi) a' := by
  classical
  let H (l : E') := if l ∈ Set.range ι then betaChi else 0
  have hn (l) : 0 ≤ H l := ite_nonneg betaChi_pos.le le_rfl
  have hm (l) : H l ≤ betaChi := by
    unfold H
    split
    exacts [le_rfl, betaChi_pos.le]
  have he : value u' v' H a' = value u v (fun _ => betaChi) a := by
    unfold value H
    rw [twisted_image e ι hι hu hv ha, twisted_image (a := 0) e ι hι hu hv (fun _ => rfl)]
  rw [← he, value_eq hn, value_eq (fun _ => betaChi_pos.le)]
  refine Real.log_le_log ?_
    (Susceptibility.Ray.tilt_mono _ _ hn hm (fun _ => le_rfl) (fun _ => le_rfl) a')
  apply zero_lt_one.trans_le
  apply (one_le_div (PhaseDiagram.XY.partition_pos _ _ _)).mpr
  apply Plane.partition_le_table
  rintro (l|x)
  exacts [hn l, le_rfl]

theorem copies (C : Type) [Fintype C] (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    value (fun l : C × E => (l.1, u l.2)) (fun l => (l.1, v l.2)) (fun l => J l.2)
        (fun l => a l.2) =
      Fintype.card C * value u v J a := by
  unfold value
  have hz : (0 : C × E → ℝ) = fun l => (0 : E → ℝ) l.2 := rfl
  rw [hz, Cylinder.twisted_copy axes _ _ hJ, Cylinder.twisted_copy axes _ _ hJ,
    Real.log_pow, Real.log_pow, mul_sub]

variable {C : Type} [Fintype C] {M : ℕ} [NeZero M]

theorem tiled (S : Cylinder.Tiling u v C M) (n : ℕ) (μ : ℝ) :
    Fintype.card C * value (Cylinder.first u n) (Cylinder.second v n) (fun _ => betaChi)
      (Cylinder.longitudinal μ) ≤
    value Prod.fst (FixedCenter.Large.target (prismMap (n + 1) M)) (fun _ => betaChi)
      (Charge.lateralTable (fun _ => μ)) := by
  rw [← copies C (fun _ => betaChi_pos.le)]
  refine compare (S.vertex n) (S.link n) (S.link_injective n) (S.link_first n)
    (S.link_second n) ?_
  rintro ⟨c, l | l⟩
  · exact ite_eq_right (S.dir_ne l.2)
  · exact ite_eq_left rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Tile
end
