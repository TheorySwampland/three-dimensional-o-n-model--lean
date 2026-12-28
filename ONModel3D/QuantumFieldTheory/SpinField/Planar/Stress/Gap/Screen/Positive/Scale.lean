module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Turn

/-! Comparison of open kernels by the partition cost of the relative angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open Predict (openKernel)

variable (x y : E → V) (J : E → ℝ) (a b : V → ℝ) (t : ℝ)

def ratio (r : V → ℝ) : ℝ :=
  Z x y (scaled x y J r) (attenuate r a + attenuate r b) 0 /
    turnZ x y (scaled x y J r) (attenuate r a) (attenuate r b) t

theorem ratio_one : ratio x y J a b t 1 = Z x y J (a+b) 0 / turnZ x y J a b t := by
  have hs : scaled x y J 1 = J := by funext e; simp [scaled]
  have he (z : V → ℝ) : attenuate 1 z = z := by funext i; simp [attenuate]
  rw [ratio, hs, he, he]

theorem ratio_pos (r : V → ℝ) : 0 < ratio x y J a b t r :=
  div_pos (Z_pos _ _ _ _ _) (turnZ_pos _ _ _ _ _ _)

variable {J a b}

omit [Fintype V] [Fintype E] in
theorem scaled_nonneg (hJ : 0 ≤ J) (r : V → ℝ) : 0 ≤ scaled x y J r :=
  fun e => mul_nonneg (mul_nonneg (hJ e) (abs_nonneg _)) (abs_nonneg _)

omit [Fintype V] in
theorem attenuate_nonneg (ha : 0 ≤ a) (r : V → ℝ) : 0 ≤ attenuate r a :=
  fun i => mul_nonneg (abs_nonneg _) (ha i)

omit [Fintype V] in
theorem attenuate_mono (ha : 0 ≤ a) {r s : V → ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    attenuate r a ≤ attenuate s a :=
  fun i => mul_le_mul_of_nonneg_right (by
    rw [abs_of_nonneg (hr i), abs_of_nonneg ((hr i).trans (hs i))]
    exact hs i) (ha i)

omit [Fintype V] [Fintype E] in
theorem scaled_mono (hJ : 0 ≤ J) {r s : V → ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    scaled x y J r ≤ scaled x y J s := by
  have h (i : V) : |r i| ≤ |s i| := by
    rw [abs_of_nonneg (hr i), abs_of_nonneg ((hr i).trans (hs i))]
    exact hs i
  exact fun e => mul_le_mul (mul_le_mul_of_nonneg_left (h _) (hJ e))
    (h _) (abs_nonneg _) (mul_nonneg (hJ e) (abs_nonneg _))

theorem ratio_mono (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) {r s : V → ℝ}
    (hr : 0 ≤ r) (hs : r ≤ s) : ratio x y J a b t r ≤ ratio x y J a b t s := by
  rw [ratio, ratio, div_le_div_iff₀ (turnZ_pos _ _ _ _ _ _) (turnZ_pos _ _ _ _ _ _), mul_comm]
  exact turnZ_ratio x y (scaled_nonneg _ _ hJ r) (attenuate_nonneg ha r)
    (attenuate_nonneg hb r) (scaled_mono x y hJ hr hs)
    (attenuate_mono ha hr hs) (attenuate_mono hb hr hs) t

omit [Fintype V] in
theorem attenuate_zero (r : V → ℝ) : attenuate r 0 = 0 := by
  funext i
  simp [attenuate]

omit [Fintype V] in
theorem attenuate_add (r a b : V → ℝ) :
    attenuate r (a+b) = attenuate r a + attenuate r b := by
  funext i
  simp [attenuate, mul_add]

omit [Fintype V] in
theorem attenuate_horizontal (r a b : V → ℝ) :
    attenuate r (horizontal a b t) = horizontal (attenuate r a) (attenuate r b) t := by
  funext i
  simp only [attenuate, horizontal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype V] in
theorem attenuate_vertical (r b : V → ℝ) :
    attenuate r (vertical b t) = vertical (attenuate r b) t := by
  funext i
  simp only [attenuate, vertical, Pi.smul_apply, smul_eq_mul]
  ring

variable [DecidableEq V]

theorem kernel_lower (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : V) :
    Slab.kernel (N := 2) 0 1 x y J (a+b) i j ≤
      openKernel (matrix x y J) (field (horizontal a b t) (vertical b t)) i j := by
  have hp := path_ratio (a' := a+b) (b' := 0) (a := horizontal a b t) (b := vertical b t)
    x y hJ (q := ratio x y J a b t) (fun r _ => (ratio_pos x y J a b t r).le)
    (fun _ _ => ratio_mono x y t hJ ha hb) (fun r _ => by
      rw [attenuate_add, attenuate_zero, attenuate_horizontal, attenuate_vertical,
        ratio, ← turnZ, div_mul_cancel₀ _ (turnZ_pos _ _ _ _ _ _).ne']) i j
  rw [ratio_one] at hp
  rw [K_parallel, openKernel, openKernel, vacuum_one, vacuum_one, ← turnZ,
    div_le_div_iff₀ (Z_pos _ _ _ _ _) (turnZ_pos _ _ _ _ _ _)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (turnZ_pos _ _ _ _ _ _)] at hp
  exact hp.trans_eq (mul_comm _ _)

theorem kernel_upper (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : V) :
    openKernel (matrix x y J) (field (horizontal a b t) (vertical b t)) i j *
      turnZ x y J a b t ≤ Slab.kernel (N := 2) 0 1 x y J (a+b) i j * Z x y J (a+b) 0 := by
  have hp := path_ratio (a := a+b) (b := 0) (a' := horizontal a b t) (b' := vertical b t)
    x y hJ (q := fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ _ _ => le_rfl) (fun r _ => by
      rw [attenuate_add, attenuate_zero, attenuate_horizontal, attenuate_vertical, one_mul]
      exact turnZ_le x y (scaled_nonneg _ _ hJ r) (attenuate_nonneg ha r)
        (attenuate_nonneg hb r) t) i j
  rw [one_mul] at hp
  rw [K_parallel, openKernel, openKernel, vacuum_one, vacuum_one, ← turnZ,
    div_mul_cancel₀ _ (turnZ_pos _ _ _ _ _ _).ne', div_mul_cancel₀ _ (Z_pos _ _ _ _ _).ne']
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
