module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Count
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting the strip width before taking the frequency limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open Word (incidentSites)
open scoped Topology Matrix.Norms.L2Operator


open Frequency

private theorem ratio {x y r : ℝ} (hx : 0 < x) (hr : 1 ≤ r) (h : 2 / x ≤ r)
    (hy : y = 2 * ((order x r : ℝ)+1)) :
    2 * (x*r) ≤ y ∧ y ≤ 4 * (x*r) := by
  have hl := Nat.lt_floor_add_one (x*r)
  have hu := Nat.floor_le (show 0 ≤ x*r by positivity)
  have hp : 2 ≤ x*r := by simpa only [mul_comm r x] using (div_le_iff₀ hx).mp h
  rw [order] at hy
  constructor <;> linarith only [hy,hl,hu,hp]

private theorem fit {H J D m : ℕ} {R : ℕ+} {a C r κ : ℝ}
    (ha : 0 < a) (hH : C+1 < (H:ℝ)*a) (hJ : κ * ((J:ℝ)+101) < a)
    (hκ : 0 < κ) (hD : 8*a < (D:ℝ)*κ) (hr : 1 ≤ r) (hrκ : 2/κ ≤ r)
    (hw : 2*(a*r) ≤ R.val ∧ (R.val:ℝ) ≤ 4*(a*r)) (hm : m = order κ r) :
    C*r + 1 ≤ ((H * R.val:ℕ):ℝ) ∧
    J*m ≤ R.val ∧ 100*m < R.val ∧ R.val ≤ D*m ∧
    64*H*R.val + 1 ≤ Energy.ticks r (256*H*a+1) := by
  have hr₀ : 0 < r := by linarith
  have h₁ : (m:ℝ) ≤ κ*r := by
    rw [hm,order]
    exact Nat.floor_le (mul_pos hκ hr₀).le
  have h₂ : κ*r ≤ 2*(m:ℝ) := by
    have hb : 2 ≤ κ*r := by simpa only [mul_comm r κ] using (div_le_iff₀ hκ).mp hrκ
    rw [hm,order]
    linarith only [hb,Nat.lt_floor_add_one (κ*r)]
  have hu : ((J:ℝ)+101)*m < a*r := by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (J:ℝ)+101)).trans_lt ?_
    rw [← mul_assoc,mul_comm ((J:ℝ)+101)]
    exact mul_lt_mul_of_pos_right hJ hr₀
  have h₇ : a*r ≤ R.val := (le_mul_of_one_le_left (mul_pos ha hr₀).le
    (by norm_num : (1:ℝ) ≤ 2)).trans hw.1
  have h₃ : ((J:ℝ)+101)*m < R.val := hu.trans_le h₇
  have h₄ : (R.val:ℝ) ≤ D*(m:ℝ) := by
    have hx := mul_lt_mul_of_pos_right hD hr₀
    have hy := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) D)
    linarith only [hx,hy,hw.2]
  have h₅ : (J:ℝ)*m ≤ R.val := by linarith only [h₃,Nat.cast_nonneg (α := ℝ) m]
  have h₆ : 100*(m:ℝ) < R.val := by
    linarith only [h₃,Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨?_,by exact_mod_cast h₅,by exact_mod_cast h₆,by exact_mod_cast h₄,?_⟩
  · rw [Nat.cast_mul]
    linarith only [hr,mul_lt_mul_of_pos_right hH hr₀,
      mul_le_mul_of_nonneg_left h₇ (Nat.cast_nonneg (α := ℝ) H)]
  · apply Nat.le_floor
    push_cast
    linarith only [hr,mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg (α := ℝ) H)]

set_option maxHeartbeats 650000 in
/-- The gap fixes one aspect ratio and one heat duration. The ratio
between the angular order and the strip width can then be made small. -/
theorem Estimate.scales (h : Estimate) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in atTop,
      ∃ B R L : ℕ, 0 < R ∧ 0 < order κ r ∧ 100 * order κ r < L ∧
        C*r + 1 ≤ B ∧ 8*(R:ℝ) + 2 ≤ δ*r ∧
        8*(2*B + 4*R) ≤ L ∧ L+1 ≤ Energy.ticks r s ∧ LocalBound L R (order κ r) := by
  let a := δ/64
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt ((C+1)/a)
  have hH₀ : 0 < H := by exact_mod_cast (lt_trans (by positivity : 0 < (C+1)/a) hH)
  rw [div_lt_iff₀ ha] at hH
  obtain ⟨J,_,hJ⟩ := h H hH₀
  refine ⟨256*H*a+1,by positivity,?_⟩
  have hk : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < a/((J:ℝ)+101) :=
    (gt_mem_nhds (by positivity : (0:ℝ) < a/((J:ℝ)+101))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hk] with κ hκ hκ'
  change 0 < κ at hκ
  rw [lt_div_iff₀ (by positivity : 0 < (J:ℝ)+101)] at hκ'
  obtain ⟨D,hD⟩ := exists_nat_gt (8*a/κ)
  have hD₀ : 0 < D := by exact_mod_cast (lt_trans (by positivity : 0 < 8*a/κ) hD)
  rw [div_lt_iff₀ hκ] at hD
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (Cylinder.Shape.eventually_width.mp (hJ D hD₀))
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (2/a),
    eventually_ge_atTop (2/κ),(order_limit ha).eventually (eventually_ge_atTop R₀.val),
    (order_limit hκ).eventually (eventually_gt_atTop 0)] with r hr hra hrκ ho hm
  let R : ℕ+ := ⟨2*(order a r+1),by omega⟩
  have hw := ratio (y := (R.val:ℝ)) ha hr hra (by simp [R])
  obtain ⟨hB,h₁,h₂,h₃,ht⟩ := fit ha hH hκ' hκ hD hr hrκ hw rfl
  have hg : 8*(R.val:ℝ)+2 ≤ δ*r := by
    have hx := (div_le_iff₀ ha).mp hra
    have hq : δ*r = 64*(a*r) := by dsimp [a]; ring
    linarith only [hx,hq,hw.2]
  have hR : R₀ ≤ R := by change R₀.val ≤ 2*(order a r+1); omega
  have he : Even R.val := ⟨_,two_mul _⟩
  have hL := Nat.le_mul_of_pos_left R.val hH₀
  refine ⟨H*R.val,R.val,64*H*R.val,R.pos,hm,?_,hB,hg,?_,ht,hR₀ R hR he _ h₁ h₃⟩
  · rw [mul_assoc]
    omega
  · rw [mul_assoc]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
