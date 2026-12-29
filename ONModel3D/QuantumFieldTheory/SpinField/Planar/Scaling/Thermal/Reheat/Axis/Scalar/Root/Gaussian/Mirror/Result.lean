module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Height
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The scalar bounds needed by the tensor rule follow from the odd gain,
the return to a closed wall and the undisplaced estimate. All three
are statements on finite rows at a single temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (innerRadius)
open Mirror (OddGain WallTransfer)
open Shell (mirror)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)}

private theorem extent_large (a : Spacing) (j : ℕ) : span a (j+1) ≤ d.extent a j := by
  have hs := span_pos a (j+1)
  have ht := d.trim_one (j+1)
  have h := Nat.le_ceil (204 * span a (j+1) * d.trim (j+1))
  have he : (d.extent a j : ℝ) = 6 * (⌈204 * span a (j+1) * d.trim (j+1)⌉₊ : ℝ) := by
    rw [extent,reportRadius,schedule_at,Nat.cast_mul]
    rfl
  rw [he]
  nlinarith only [h,hs,mul_le_mul_of_nonneg_left ht hs.le]

/-- The displaced part at one wall. Below twice the comparison radius
the fixed ratio is absorbed, beyond it the wall transfer is used. -/
private theorem wall {b : Length.Band} {X : Observable} {p θ C B G : ℝ} {R r n κ : ℕ}
    (hw : ∀ (b : Length.Band) (r L : ℕ) (X : SpinConfiguration 2 → ℝ) (A : ℝ), 1 ≤ r → R ≤ r →
      2*r ≤ L → (L:ℝ) * m b ≤ θ → Continuous X → DependsOn X (box r : Set Site) → 0 ≤ A →
      (∀ h : ℕ, 2*r ≤ h → h ≤ L → (h:ℝ)^p * mirror (XY.freeState b) X h ≤ A) →
      (L:ℝ)^p * Volume.prediction b X L ≤ C * ((r:ℝ)^p * Volume.prediction b X r + A))
    (hp : 0 ≤ p) (hC : 0 < C) (hB : 0 ≤ B) (hG : 0 ≤ G) (hr : 1 ≤ r) (hR : R ≤ r) (hκ : 3 ≤ κ)
    (hX : Continuous X) (hdep : DependsOn X (box (2*r) : Set Site)) (hn : 6*r ≤ n)
    (hθ : (n:ℝ) * m b ≤ θ)
    (hpred : ∀ l : ℕ, 3*r ≤ l → Volume.prediction b X l ≤ B)
    (hm : ∀ h : ℕ, 2*(κ*r) ≤ h → h ≤ n → mirror (XY.freeState b) X h ≤ G * ((r:ℝ)/h)^p) :
    Volume.prediction b X n ≤
      (C * ((κ:ℝ)^p * B + G) + B * (2*κ)^p) * ((r:ℝ)/n)^p := by
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ₀ : 0 < (κ:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < ((r:ℝ)/n)^p := Real.rpow_pos_of_pos (by positivity) _
  have hrp : 0 < (r:ℝ)^p := Real.rpow_pos_of_pos hr₀ p
  have hnp : 0 < (n:ℝ)^p := Real.rpow_pos_of_pos hn₀ p
  rcases le_total (2*(κ*r)) n with hl | hl
  · have h := hw b (κ*r) n X (G * (r:ℝ)^p) (Nat.mul_pos (by omega) hr)
      (hR.trans (Nat.le_mul_of_pos_left r (by omega))) hl hθ hX
      (hdep.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.mul_le_mul_right r (by omega)))))
      (by positivity) fun h h₁ h₂ => by
        have hh : 0 < (h:ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos two_pos
          (Nat.mul_pos (by omega) hr)).trans_le h₁)
        have hhp := Real.rpow_pos_of_pos hh p
        refine (mul_le_mul_of_nonneg_left (hm h h₁ h₂) hhp.le).trans_eq ?_
        rw [Real.div_rpow hr₀.le hh.le]
        field_simp
    have hq := hpred (κ*r) (Nat.mul_le_mul_right r hκ)
    rw [Nat.cast_mul,Real.mul_rpow hκ₀.le hr₀.le] at h
    have h' : (n:ℝ)^p * Volume.prediction b X n ≤ C * ((κ:ℝ)^p * B + G) * (r:ℝ)^p := by
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (κ:ℝ)^p * (r:ℝ)^p)
      nlinarith only [mul_le_mul_of_nonneg_left this hC.le]
    have hh : Volume.prediction b X n ≤ C * ((κ:ℝ)^p * B + G) * ((r:ℝ)/n)^p := by
      rw [Real.div_rpow hr₀.le hn₀.le,← mul_div_assoc,le_div_iff₀ hnp,mul_comm]
      exact h'
    refine hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx.le)
  · have hy : 1 ≤ (2*(κ:ℝ)) * ((r:ℝ)/n) := by
      rw [← mul_div_assoc,le_div_iff₀ hn₀,one_mul]
      exact_mod_cast (by linarith only [hl] : n ≤ 2*κ*r)
    have ht := Real.one_le_rpow hy hp
    rw [Real.mul_rpow (by positivity) (by positivity)] at ht
    refine (hpred n (by omega)).trans ((le_mul_of_one_le_right hB ht).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx.le

theorem scalarBounds {R k : ℕ} {θ ε C H q γ : ℝ} (ho : OddGain R k θ ε C) (hθ : 0 < θ)
    (hε : 0 < ε) (hC : 0 ≤ C) (hw : WallTransfer) (hu : d.Undisplaced S K H q γ)
    (hH : 0 ≤ H) (hγ : 0 < γ) :
    ∃ U q' γ' : ℝ, 0 ≤ U ∧ 0 ≤ q' ∧ 0 < γ' ∧ d.ScalarBounds S K U q' γ' := by
  obtain ⟨γ₁,G,hγ₁,hG,hmir⟩ := Mirror.displacement d ho hε hC
  obtain ⟨R₁,θ₁,C₁,hθ₁,hC₁,hwall⟩ := hw (3+γ₁) (by positivity)
  obtain ⟨D,hD,hnest⟩ := Volume.prediction_nested Current.bounded_twist
  obtain ⟨P,hP,hraw⟩ := d.raw_prediction
  have hD₀ := zero_le_one.trans hD
  let κ := 4+k
  let B := P + D*H
  let U := D*H + (C₁ * ((κ:ℝ)^(3+γ₁) * B + G) + B * (2*κ)^(3+γ₁))
  refine ⟨U,max q 27,min γ₁ γ,by unfold U B; positivity,
    le_max_of_le_right (by norm_num),lt_min hγ₁ hγ,?_⟩
  filter_upwards [hu] with j hj
  intro Q hQ b a z h
  have hm : ∀ᶠ i in atTop, (a i).val⁻¹ * m (b i) ≤ min θ θ₁ :=
    h.mass.eventually_le_const (lt_min hθ hθ₁)
  filter_upwards [hj Q hQ b a z h,d.has_pair h.fine j,hm,
    (span_large h.fine j).eventually_ge_atTop 4,(span_large h.fine (j+1)).eventually_ge_atTop 4,
    (span_large h.fine (j+1)).eventually_ge_atTop (3*(R+R₁:ℕ):ℝ)] with i hi ⟨N,hN⟩ hmi h₀ h₁ hlarge
  intro c n hn hn'
  let r := 2*N.reach
  let e := d.extent (a i) j
  let V := d.increment N (b i) c
  let Y := shiftSum r V - total r V
  let T := d.correction N (b i) j c + total r V
  let L := (span (a i) (j+1))⁻¹ ^ 3 * d.trim (j+1)^(max q 27)
  have hs := span_pos (a i) (j+1)
  have ht := d.trim_one (j+1)
  have ht₀ := zero_lt_one.trans_le ht
  have hL : 0 < L := by unfold L; positivity
  have he : e = 3*r := hN.extent_eq
  have hr : 1 ≤ r := by have := hN.reach_pos; unfold r; omega
  have hRe : R + R₁ ≤ r := by
    have h₂ := hlarge.trans (d.extent_large (a i) j)
    have h₃ : 3*(R+R₁) ≤ e := by exact_mod_cast h₂
    omega
  have hn₀ : 0 < n := by omega
  have hnm : (n:ℝ) * m (b i) ≤ min θ θ₁ := by
    refine (mul_le_mul_of_nonneg_right ?_ (m_nonneg (Length.in_band (b i).property))).trans hmi
    refine (Nat.cast_le.mpr hn').trans ((Nat.floor_le
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) (a i).property.le))).trans ?_)
    rw [← one_div]
    exact one_div_le_one_div_of_le (a i).property
      (le_mul_of_one_le_left (a i).property.le (by norm_num))
  obtain ⟨hsplit,hcY,hdY,hcT,hdT⟩ := displaced_split hN (b i) c
  have hpow {x : ℝ} (hx : x ≤ max q 27) : d.trim (j+1)^x ≤ d.trim (j+1)^(max q 27) :=
    Real.rpow_le_rpow_of_exponent_le ht hx
  have h27 : d.trim (j+1)^(27:ℕ) ≤ d.trim (j+1)^(max q 27) := by
    rw [← Real.rpow_natCast]
    exact hpow (by exact_mod_cast le_max_right q 27)
  have h24 : d.trim (j+1)^(24:ℕ) ≤ d.trim (j+1)^(max q 27) :=
    (pow_le_pow_right₀ ht (by decide)).trans h27
  have hs₃ : 0 ≤ (span (a i) (j+1))⁻¹ ^ 3 := by positivity
  have hf := fraction_pos j
  have hTfirst (l : ℕ) (hl : e ≤ l) :
      Volume.prediction (b i) T l ≤ D*H*L * fraction j^(3+γ) := by
    refine (hnest (b i) (by omega : 1 ≤ e) hl hcT (hdT.mono (Finset.coe_subset.mpr
      (Cut.box_subset (by omega))))).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hi N hN c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow (le_max_left _ _)) hs₃) hH)
      (Real.rpow_nonneg hf.le _))) hD₀).trans_eq ?_
    unfold L
    ring
  have hTl (l : ℕ) (hl : e ≤ l) : Volume.prediction (b i) T l ≤ D*H*L :=
    (hTfirst l hl).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hf.le (fraction_le j) (by positivity)))
  have hYl (l : ℕ) (hl : 3*r ≤ l) : Volume.prediction (b i) Y l ≤ B*L := by
    have hl' : e ≤ l := he.le.trans hl
    have hY : Y = (d.raw (b i) (a i) (j+1) c - d.raw (b i) (a i) j c) - T := by
      rw [hsplit]
      exact (add_sub_cancel_left _ _).symm
    have hx := (hraw (b i) (a i) j l c h₀ h₁ hl').trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h24 hs₃) hP)
    rw [hY]
    refine (Volume.prediction_sub_le (b i) l ((d.raw_local _ _ _ c).1.sub
      (d.raw_local _ _ _ c).1) hcT).trans ((add_le_add hx (hTl l hl')).trans_eq ?_)
    unfold B L
    ring
  have hYn := wall hwall (by positivity) hC₁ (by unfold B; positivity : 0 ≤ B*L)
    (by positivity : 0 ≤ G*L) hr (by omega) (by unfold κ; omega : 3 ≤ κ) hcY hdY (by omega)
    (hnm.trans (min_le_right _ _)) hYl fun l h₂ h₃ => by
      have h₄ : 8*r ≤ 2*(κ*r) := by unfold κ; nlinarith only [Nat.zero_le (k*r)]
      have h₅ : k*(2*N.reach) ≤ κ*r := Nat.mul_le_mul_right r (by unfold κ; omega)
      refine (hmir hN (b i) c l (by omega) (h₄.trans h₂) (by omega)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₃)
          (m_nonneg (Length.in_band (b i).property))).trans (hnm.trans (min_le_left _ _)))).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h27 hs₃) hG.le) (Real.rpow_nonneg (by positivity) _)
  have hn₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  let x := (e:ℝ)/n
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) hn₁
  have hx' : x ≤ 1 := (div_le_one hn₁).mpr (Nat.cast_le.mpr (by omega))
  have hrx : (r:ℝ)/n ≤ x := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn₁.le
  have hfx := d.lower_fraction (a i) j hn₀ hn'
  have he₁ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min γ₁ γ ≤ 3+γ₁ from add_le_add_right (min_le_left _ _) _)
  have he₂ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min γ₁ γ ≤ 3+γ from add_le_add_right (min_le_right _ _) _)
  have hT' : Volume.prediction (b i) T n ≤ D*H*L * x^(3+min γ₁ γ) :=
    (hTfirst n (by omega)).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow hf.le hfx (by positivity)).trans he₂) (by positivity))
  have hY' : Volume.prediction (b i) Y n ≤
      (C₁ * ((κ:ℝ)^(3+γ₁) * B + G) + B * (2*κ)^(3+γ₁)) * L * x^(3+min γ₁ γ) := by
    refine hYn.trans ((mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (by positivity) hrx (by positivity)).trans he₁)
      (by unfold B; positivity)).trans_eq ?_)
    ring
  rw [hsplit]
  refine (Volume.prediction_add_le (b i) n hcT hcY).trans ((add_le_add hT' hY').trans_eq ?_)
  change _ = U * L * x^(3+min γ₁ γ)
  unfold U
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
