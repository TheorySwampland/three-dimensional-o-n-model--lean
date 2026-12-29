module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder

/-! Hold the exterior vertex at squared radius zero or one. Before
the first visit to this vertex both graph evolutions use identical
holding times. Vacuum ratios compare at any starting clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge Bridge.Sector
open Function (update update_of_ne update_comm)

variable {I E : Type} [DecidableEq I] (o : I) {q Q : I → ℝ} {b : ℝ}

def hold (o : I) (b : ℝ) (q : I → ℝ) := update q o b

theorem continuous_hold (b : ℝ) : Continuous (hold o b) :=
  continuous_id.update _ continuous_const

theorem hold_at (b : ℝ) (q : I → ℝ) : hold o b q o = b := by simp [hold]

theorem hold_ne {i : I} (hi : i ≠ o) (b : ℝ) (q : I → ℝ) : hold o b q i = q i :=
  update_of_ne hi _ _

theorem hold_update {i : I} (hi : i ≠ o) (b : ℝ) (q : I → ℝ) (t : ℝ) :
    update (hold o b q) i t = hold o b (update q i t) := update_comm hi.symm _ _ _

theorem hold_nonneg (hq : 0 ≤ q) (hb : 0 ≤ b) : 0 ≤ hold o b q :=
  update_nonneg hq o hb

theorem hold_le (hq : q ≤ 1) (hb : b ≤ 1) : hold o b q ≤ 1 := by
  intro i
  by_cases hi : i = o
  · subst i
    exact (hold_at o _ _).le.trans hb
  exact (hold_ne o hi _ _).le.trans (hq i)

theorem hold_mono (b : ℝ) (h : q ≤ Q) : hold o b q ≤ hold o b Q := by
  intro i
  by_cases hi : i = o
  · subst i
    rw [hold_at,hold_at]
  rw [hold_ne o hi,hold_ne o hi]
  exact h i

variable [Fintype I] [Fintype E] (g : Graph I E)

theorem vacuum_ratio (h : q ≤ Q) :
    vacuum g (hold o 1 q) * vacuum g (hold o 0 Q) ≤
      vacuum g (hold o 0 q) * vacuum g (hold o 1 Q) := by
  have hlo : hold o 0 q ≤ hold o 1 q := by
    intro i
    by_cases hi : i = o
    · subst i
      rw [hold_at,hold_at]
      exact zero_le_one
    rw [hold_ne o hi,hold_ne o hi]
  refine OrderedPhase.Radial.rotor_partition_lattice g.charge (g.weaken_nonneg (hold o 0 q))
    (g.weaken_mono hlo) (g.weaken_mono (hold_mono o 0 h)) ?_
  intro e
  by_cases hl : g.left e = o
  · simp only [Pi.sub_apply,Graph.weaken,hl,hold_at,Real.sqrt_zero,mul_zero,zero_mul,sub_zero]
    simpa only [Graph.weaken,hl,hold_at] using g.weaken_mono (hold_mono o 1 h) e
  by_cases hr : g.right e = o
  · simp only [Pi.sub_apply,Graph.weaken,hr,hold_at,Real.sqrt_zero,mul_zero,sub_zero]
    simpa only [Graph.weaken,hr,hold_at] using g.weaken_mono (hold_mono o 1 h) e
  simp only [Pi.sub_apply,Graph.weaken,hold_ne o hl,hold_ne o hr,sub_self,le_refl]

omit [DecidableEq I] in
theorem endpoint_eq (q w : I → ℝ) (i : I) :
    endpoint g q w i = vacuum g q * ∑ b, w b * response g q i b := by
  simp only [endpoint,source_eq,Finset.mul_sum,mul_left_comm]

omit [DecidableEq I] in
theorem endpoint_nonneg {w : I → ℝ} (hw : 0 ≤ w) (q : I → ℝ) (i : I) :
    0 ≤ endpoint g q w i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hw _) (source_nonneg g _ _ _)

theorem first_hit (p n : I → ℕ) (hq : 0 ≤ q) (hQ : q ≤ 1) {w : I → ℝ}
    (hw : 0 ≤ w) (h : residual g 1 (p + Pi.single o 1) n ≤ w o) :
    tagged g (hold o 1 q) (p + Pi.single o 1) n ≤ endpoint g (hold o 1 q) w o := by
  rw [tagged_eq,endpoint_eq]
  apply mul_le_mul_of_nonneg_left _ (vacuum_pos _ _).le
  refine ((residual_mono g (hold_le o hQ le_rfl) _ _).trans h).trans ?_
  have he : response g (hold o 1 q) o o = 1 := by
    rw [response_self g (hold_nonneg o hq zero_le_one),hold_at]
  exact le_trans (by rw [he,mul_one]) (Finset.single_le_sum
    (f := fun j => w j * response g (hold o 1 q) o j)
    (fun _ _ => mul_nonneg (hw _) (response_nonneg g _ _ _)) (Finset.mem_univ o))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
