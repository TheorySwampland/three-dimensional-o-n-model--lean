module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region.Definition

/-! The two windows in ratio/arm.md (3)–(4) and
embedding/association/peak.md (5)–(6). In the narrow cone the reflected
displacement error is smaller than the axial gain. On the outer window
it is smaller than the axial correlation at twice the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone

open Filter MeasureTheory
open Critical (pointDecayConstant pointDecayConstant_pos)
open Region (InCone InOuter)

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {v u : ℕ} {a b d θ : ℝ} {z : Site}

private theorem transverse_sub (x z : Site) :
    x - z - Pi.single 0 ((x-z) 0) =
      (x - Pi.single 0 (x 0)) - (z - Pi.single 0 (z 0)) := by
  rw [Pi.sub_apply,Pi.single_sub]
  abel

private theorem cone_gain (hν : IsFreeBoundaryState β ν)
    (hb : 0 < b) (hdb : d ≤ b / 12)
    (hgain : ∀ k : ℕ, k ≤ v →
      b * ((k : ℝ) / v) * axial ν v ≤ axial ν (v-k) - axial ν v)
    (huv : u ≤ v) (hz : InCone θ u z) :
    2 * d * ((u : ℝ) / v) * axial ν v ≤ axial ν (v-(z 0).toNat) - axial ν v := by
  have hz0 : 0 ≤ z 0 := by
    exact_mod_cast (show (0 : ℝ) ≤ z 0 from le_trans (by positivity) hz.1)
  have he : ((z 0).toNat : ℝ) = (z 0 : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hz0]
  have hkv : (z 0).toNat ≤ v := by
    have hi : ((z 0).toNat : ℝ) ≤ v := by
      rw [he]
      linarith only [hz.2.1,(Nat.cast_le.mpr huv : (u : ℝ) ≤ v),Nat.cast_nonneg (α := ℝ) u]
    exact_mod_cast hi
  refine le_trans ?_ (hgain _ hkv)
  apply mul_le_mul_of_nonneg_right _ (axial_nonneg hν v)
  rw [← mul_div_assoc,← mul_div_assoc,he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hdb (Nat.cast_nonneg (α := ℝ) u),
    mul_le_mul_of_nonneg_left hz.1 hb.le]

private theorem twice_bound (hν : IsFreeBoundaryState β ν)
    (hv : 0 < v) (hd : 0 < d) (hda : d ≤ a / (2 * pointDecayConstant))
    (h : a * (boxSum ν v / (v : ℝ)^3) ≤ axial ν (2*v)) :
    2 * d * axial ν v ≤ axial ν (2*v) := by
  have hC := pointDecayConstant_pos
  have hp := boxSum_pos hν v
  calc
    _ ≤ 2 * d * (pointDecayConstant * boxSum ν v / (v : ℝ)^3) :=
      mul_le_mul_of_nonneg_left (axial_upper hν hv) (by positivity)
    _ = d * (2 * pointDecayConstant) * (boxSum ν v / (v : ℝ)^3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hda)
      (by positivity : 0 ≤ boxSum ν v / (v : ℝ)^3)).trans h

private def AxisEstimate (ν : ProbabilityMeasure (SpinConfiguration 2))
    (θ d : ℝ) (v : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ v → ∀ y : Site, 3 / 4 * (v : ℝ) ≤ (y 0 : ℝ) →
    ‖y - Pi.single 0 (y 0)‖ ≤ 2 * θ * m →
    axial ν (y 0).toNat - d * ((m : ℝ) / v) * axial ν v ≤ twoPoint ν y

private theorem to_axis (hw : ∀ m : ℕ, m ≤ v → ∀ x w : Site,
    3 / 4 * (v : ℝ) ≤ ‖x‖ → ‖w‖ ≤ 2 * θ * m →
    |twoPoint ν (x+w) - twoPoint ν x| ≤ d * ((m : ℝ) / v) * axial ν v) :
    AxisEstimate ν θ d v := by
  intro m hm y hy hy'
  have hy0 : 0 ≤ (y 0 : ℝ) := le_trans (by positivity) hy
  have hy0' : 0 ≤ y 0 := by exact_mod_cast hy0
  let p : Site := Pi.single 0 (y 0)
  have hy1 : 3 / 4 * (v : ℝ) ≤ ‖p‖ := by
    unfold p
    rw [Pi.norm_single,Int.norm_eq_abs,abs_of_nonneg hy0]
    exact hy
  have he := hw m hm p (y - p) hy1 hy'
  rw [add_comm p,sub_add_cancel,abs_sub_comm] at he
  rw [axial,Int.toNat_of_nonneg hy0']
  exact sub_le_comm.mp ((le_abs_self _).trans he)

private theorem outer_bound (hν : IsFreeBoundaryState β ν) (haxis : AxisEstimate ν θ d v)
    (hv : 0 < (v : ℝ)) (ht : 2 * d * axial ν v ≤ axial ν (2*v))
    (y : Site) (hy : 3 / 4 * (v : ℝ) ≤ (y 0 : ℝ)) (hy' : (y 0 : ℝ) ≤ 2 * v)
    (hyr : ‖y - Pi.single 0 (y 0)‖ ≤ 2 * θ * v) :
    d * axial ν v ≤ twoPoint ν y := by
  have hl := haxis v le_rfl y hy hyr
  rw [div_self hv.ne',mul_one] at hl
  have hyv : (y 0).toNat ≤ 2*v := Int.toNat_le.mpr (by exact_mod_cast hy')
  linarith only [ht,hl,axial_antitone hν hyv]

private theorem far_bound (haxis : AxisEstimate ν θ d v)
    (huv : u ≤ v) (hz : InCone θ u z)
    (hg : 2 * d * ((u : ℝ) / v) * axial ν v ≤ axial ν (v-(z 0).toNat) - axial ν v) :
    d * ((u : ℝ) / v) * axial ν v ≤ twoPoint ν (Pi.single 0 (v : ℤ) - z) - axial ν v := by
  have huv' : (u : ℝ) ≤ v := Nat.cast_le.mpr huv
  have hz0 : 0 ≤ z 0 := by
    exact_mod_cast (show (0 : ℝ) ≤ z 0 from le_trans (by positivity) hz.1)
  have he := haxis u huv (Pi.single 0 (v : ℤ) - z) (by
    rw [Pi.sub_apply,Pi.single_eq_same,Int.cast_sub,Int.cast_natCast]
    linarith only [hz.2.1,huv',Nat.cast_nonneg (α := ℝ) v]) (by
    rw [transverse_sub,Pi.single_eq_same,sub_self,zero_sub,norm_neg]
    linarith only [hz.2.2,norm_nonneg (z - Pi.single 0 (z 0))])
  rw [Pi.sub_apply,Pi.single_eq_same,show ((v : ℤ) - z 0).toNat = v - (z 0).toNat by omega] at he
  linarith only [he,hg]

/-- The same aperture and lower constant work for all pairs of radii.
Only the outer endpoint needs an axial lower bound. -/
theorem comparison (hν : IsFreeBoundaryState β ν) (ha : 0 < a) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/100 ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ v : ℕ in atTop,
      a * (boxSum ν v / (v : ℝ)^3) ≤ axial ν (2*v) →
      ∀ u : ℕ, 0 < u → u ≤ v → ∀ z : Site, InCone θ u z →
        d * ((u : ℝ) / v) * axial ν v ≤ twoPoint ν (Pi.single 0 (v : ℤ) - z) - axial ν v ∧
        ∀ x : Site, InOuter θ v x →
          d * axial ν v ≤ twoPoint ν x ∧ d * axial ν v ≤ twoPoint ν (x-z) := by
  obtain ⟨b,hb,hgain⟩ := exists_axial_gain hν ha
  let d := min (b / 12) (a / (2 * pointDecayConstant))
  have hd : 0 < d := by have := pointDecayConstant_pos; unfold d; positivity
  obtain ⟨θ,hθ,hθ',hw⟩ := exists_width hν ha hd
  refine ⟨θ,hθ,hθ',d,hd,?_⟩
  filter_upwards [eventually_ge_atTop 16] with v hv
  intro h
  have hv0 : 0 < v := by omega
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv0
  have hlow := h.trans (axial_antitone hν (show v ≤ 2*v by omega))
  have ht := twice_bound hν hv0 hd (min_le_right _ _) h
  have haxis := to_axis (hw v hv hlow)
  have houter := outer_bound hν haxis hv' ht
  intro u _ huv z hz
  have huv' : (u : ℝ) ≤ v := Nat.cast_le.mpr huv
  have hzu := Nat.cast_nonneg (α := ℝ) u
  have hzv := mul_le_mul_of_nonneg_left huv' hθ.le
  refine ⟨far_bound haxis huv hz (cone_gain hν hb (min_le_left _ _) (hgain v hv0 hlow) huv hz),?_⟩
  intro x hx
  constructor
  · apply houter x
    · linarith only [hv',hx.1]
    · linarith only [hv',hx.2.1]
    · linarith only [hx.2.2,norm_nonneg (x - Pi.single 0 (x 0))]
  · apply houter (x-z)
    · rw [Pi.sub_apply,Int.cast_sub]
      linarith only [hx.1,hz.2.1,huv',hv']
    · rw [Pi.sub_apply,Int.cast_sub]
      linarith only [hx.2.1,hz.1,hzu,hv']
    · rw [transverse_sub]
      exact (norm_sub_le _ _).trans (by linarith only [hx.2.2,hz.2.2,hzv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone
