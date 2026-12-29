module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exponent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Calibration

/-! Transport a finite approximation of an ordinary cubic vector to a
larger sphere. The finite physical band records the cutoff error, while
the orthogonal remainder pays the actual radial gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference MeasureTheory Meet.Reading Stress Finset
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Gap)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Letter.Packet.Field.Low (Outer Setup band)
open Stress.Insertion.Radial (UnitRadius flow flow_symm band_invariant)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r n : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he 3}
    (p : Projection z) (w : Letter.Period.Neutral s)

theorem ordinary_flow {α : ℝ} (hg : Gap v.system α) (j : Fin r)
    {x : regular v.fixed} {f : (↥(box n) → A) → ℝ}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f)
    {R : Spacing} (hR : 1 ≤ R.val) (hr : (Model.ball n).val ≤ R.val) :
    let t := (Model.ball n).val/R.val
    ‖flow (magneticExtension (normalizedKernel Q)) Δ t ((v.cylinder f).read v.system) -
        (R.val^3)⁻¹ • s.vector j‖ ≤
      t^α * (2*‖x.val‖) + (Fintype.card (ModeIndex Q Δ):ℝ) *
        ‖readings he x - readings he (p.ordinary w j)‖ := by
  intro t
  let U := band Q Δ
  let _ : FiniteDimensional ℝ U := v.system.finite 3
  let y := (v.cylinder f).read v.system
  let a := (Model.ball n).val
  let P := U.starProjection y
  let T := flow (magneticExtension (normalizedKernel Q)) Δ t
  let b := (modeFrame v).basis
  have ha : 0 < a := (Model.ball n).property
  have ht : UnitRadius t := ⟨div_pos ha R.property,(div_le_one R.property).mpr hr⟩
  have hP : P ∈ U := U.starProjection_apply_mem _
  have hZ : s.vector j ∈ U := (mem_eigen.mp (s.mode j).1).band
  let L := T P - (R.val^3)⁻¹ • s.vector j
  have hL : L ∈ U :=
    U.sub_mem (band_invariant v.system.geometry.conformal v.system.geometry.bounded ht 3 P hP)
      (U.smul_mem _ hZ)
  have hlow (i : ModeIndex Q Δ) :
      ⟪L,modeVector v i⟫ =
        R.val^(-modeDegree v i) * (readings he x i - readings he (p.ordinary w j) i) := by
    have hi := U.inner_left_of_mem_orthogonal (b i).property
      (U.sub_starProjection_mem_orthogonal y)
    change ⟪y-P,modeVector v i⟫ = 0 at hi
    rw [inner_sub_left,sub_eq_zero] at hi
    have hmode := (modeFrame v).law i t ht
    have hl : ⟪T P,modeVector v i⟫ = R.val^(-modeDegree v i) * readings he x i := by
      change ⟪flow _ Δ t P,modeVector v i⟫ = _
      rw [flow_symm v.system.geometry.conformal v.system.geometry.bounded ht,
        hmode,real_inner_smul_right,← hi,readings_local he hx,← mul_assoc]
      change (a/R.val) ^ modeDegree v i * ⟪y,modeVector v i⟫ =
        (R.val^(-modeDegree v i) * a^modeDegree v i) * ⟪y,modeVector v i⟫
      rw [Real.div_rpow ha.le R.property.le,Real.rpow_neg R.property.le,div_eq_inv_mul]
    have hz : (R.val^3)⁻¹ * ⟪s.vector j,modeVector v i⟫ =
        R.val^(-modeDegree v i) * readings he (p.ordinary w j) i := by
      rw [ordinary_read]
      by_cases hi : modeDegree v i = 3
      · rw [hi,Real.rpow_neg R.property.le,Real.rpow_ofNat]
      · rw [lower_mode_orthogonal (s := s) j i hi,mul_zero,mul_zero]
    change ⟪T P - (R.val^3)⁻¹ • s.vector j,modeVector v i⟫ = _
    rw [inner_sub_left,real_inner_smul_left,hl,hz,mul_sub]
  have hrepr : ∑ i, ⟪L,modeVector v i⟫ • modeVector v i = L := by
    let l : U := ⟨L,hL⟩
    calc
      _ = ∑ i, ⟪b i,l⟫ • (b i).val := by
        refine sum_congr rfl fun i _ => ?_
        change ⟪L,modeVector v i⟫ • modeVector v i =
          ⟪modeVector v i,L⟫ • modeVector v i
        rw [real_inner_comm L]
      _ = L := by
        simpa only [map_sum,map_smul,Submodule.subtype_apply] using
          congrArg U.subtype (b.sum_repr' l)
  have hsmall : ‖L‖ ≤ (Fintype.card (ModeIndex Q Δ):ℝ) *
      ‖readings he x - readings he (p.ordinary w j)‖ := by
    rw [← hrepr]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : ModeIndex Q Δ, ‖readings he x - readings he (p.ordinary w j)‖ := by
        refine sum_le_sum fun i _ => ?_
        have hn : ‖modeVector v i‖ = 1 := b.orthonormal.1 i
        have hfactor : R.val^(-modeDegree v i) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hR
            (neg_nonpos.mpr (modeDegree_range v i).1)).trans_eq (Real.rpow_zero _)
        rw [norm_smul,hn,mul_one,hlow,Real.norm_eq_abs,abs_mul,
          abs_of_nonneg (Real.rpow_nonneg R.property.le _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hfactor).trans (by
          simpa only [Pi.sub_apply,Real.norm_eq_abs] using
            norm_le_pi_norm (readings he x - readings he (p.ordinary w j)) i)
      _ = _ := by simp [nsmul_eq_mul]
  have hhigh : ‖T (y-P)‖ ≤ t^α * (2*‖x.val‖) := by
    refine (Multiple.Expansion.orthogonal_decay v.system.geometry.conformal v.system.geometry.bounded
      ((by norm_num : (0:ℝ) ≤ 3).trans hg.1.le) ht ?_).trans ?_
    · rw [hg.2]
      exact U.sub_starProjection_mem_orthogonal y
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _)
    have hnorm : ‖y‖ ≤ ‖x.val‖ := by
      rw [hx]
      exact Low.cylinder_bound f
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add hnorm ((U.norm_starProjection_apply_le y).trans hnorm)
  change ‖T y - (R.val^3)⁻¹ • s.vector j‖ ≤ _
  have hsum : T y - (R.val^3)⁻¹ • s.vector j = T (y-P) + L := by
    rw [map_sub]
    dsimp only [L]
    abel
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add hhigh hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
