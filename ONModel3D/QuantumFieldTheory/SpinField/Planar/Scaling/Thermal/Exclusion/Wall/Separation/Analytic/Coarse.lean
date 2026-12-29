module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Long

/-! Free-wall regularity for finite physical displacements. The
power transfer is performed at fixed order and fixed separation.
The constant is independent of the lattice displacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Construction.Displacement (inBox_bounded stepCost stepCost_pos)
open NonGaussian.Threshold (free_at_chi)

variable {X : Observable} {a r w h n p : ℕ} {I : List Site} {B : ℝ}

theorem coarse_mirror (hX : IsBoundedObservable X) (hx : DependsOn X (box a : Set Site))
    (hw : ∀ u ∈ I, u ∈ box w) (hi : I.length = n)
    (hh : 4*(a+n+n*w) ≤ h) (hp : 4 ≤ h)
    (hm : ((h/4:ℕ):ℝ)^p * mirror (freeState betaChi) X (h/4) ≤ B) :
    (h:ℝ)^(p+n) * mirror (freeState betaChi) (jumps I X) h ≤
      (w:ℝ)^n * ((24*stepCost*n)^n * 8^p * B) := by
  have hu := jumps_mirror (inBox_bounded _ hX hx) hw hi hh (by omega)
  have hv : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := stepCost_pos
  have he : (h:ℝ) ≤ 8 * ((h/4:ℕ):ℝ) := by exact_mod_cast (show h ≤ 8*(h/4) by omega)
  have h₁ : (h:ℝ)^p * mirror (freeState betaChi) X (h/4) ≤ 8^p * B := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he p)
      (mirror_nonneg ..)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (h:ℝ)^(p+n))).trans ?_
  rw [pow_add,div_pow,mul_pow (24*stepCost*n)]
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ (w:ℝ)^n * (24*stepCost*n)^n)).trans_eq (by ring))
  field_simp

theorem coarse_price (ht : Current.BoundedTwist) (p n : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ {a w L : ℕ} {B : ℝ} {X : Observable}
      {I : List Site}, 2 ≤ a → 2*(a+n+n*w) ≤ r → n*w+4*a < r → 2*r ≤ L →
      0 ≤ B → I.length = n → (∀ u ∈ I, u ∈ box w) →
      IsBoundedObservable X → DependsOn X (box a : Set Site) →
      (r:ℝ)^(p+n) * prediction X a ≤ (w:ℝ)^n * B →
      (∀ h, r/2 ≤ h → h ≤ L → (h:ℝ)^p * mirror (freeState betaChi) X h ≤ B) →
      (L:ℝ)^(p+n) * prediction (jumps I X) L ≤ (w:ℝ)^n * (K*B) := by
  obtain ⟨C,hC,hc⟩ := jumps_seed ht
  obtain ⟨D,hD,hd⟩ := transfers free_at_chi ht (Nat.cast_nonneg (p+n) : (0:ℝ) ≤ _)
  have hk := stepCost_pos
  refine ⟨D*(2^n*C+(24*stepCost*n)^n*8^p),by positivity,?_⟩
  filter_upwards [hd] with r hr a w L B X I ha hs hr' hl hb hi hw hX hx h₀ hm
  have hseed := hc ha hX hx I hw (by rw [hi]; exact hr')
  rw [hi] at hseed
  have h₁ : (r:ℝ)^(p+n) * prediction (jumps I X) r ≤ 2^n*C*((w:ℝ)^n * B) := by
    refine (mul_le_mul_of_nonneg_left hseed (by positivity : 0 ≤ (r:ℝ)^(p+n))).trans ?_
    rw [← mul_assoc (2^n),mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  have h₂ := jumps_inside (inBox_bounded _ hX hx) hw
  have he := hr L hl _ (jumps_bounded hX I) (h₂.enlarge
    (by rw [hi]; omega : a+I.length*w ≤ r)).dependsOn
    ((w:ℝ)^n * ((24*stepCost*n)^n * 8^p * B)) (by positivity) (fun h hh hu => by
      rw [Real.rpow_natCast]
      exact coarse_mirror hX hx hw hi (by omega) (by omega) (hm (h/4) (by omega) (by omega)))
  rw [Real.rpow_natCast,Real.rpow_natCast] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hD.le).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
