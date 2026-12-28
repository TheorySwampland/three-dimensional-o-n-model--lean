module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Superposition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Bound

/-!
# Size of a rigid jet in a local frame

One angular label costs one unit. A translation label costs the radius.
All estimates are stated without division by that radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

/-- Number of position derivatives in a mixed reading. -/
def steps {n : ℕ} (b : Fin n → Label) : ℕ :=
  (Finset.univ.filter fun i => (b i).1 = 0).card

def cost (r : ℝ) (b : Label) : ℝ := if b.1 = 0 then r else 1

variable {r D : ℝ} {o : Point 2}

theorem cost_nonneg (hr : 0 ≤ r) (b : Label) : 0 ≤ cost r b := by
  unfold cost
  split <;> positivity

theorem cost_prod {n : ℕ} (r : ℝ) (b : Fin n → Label) :
    (∏ i, cost r (b i)) = r ^ steps b := by
  simp only [cost, steps, ← Finset.prod_filter, Finset.prod_const]

theorem cost_probe (hr : 0 ≤ r) (b : Label) : r * ‖(probe b).1‖ ≤ cost r b := by
  by_cases h : b.1 = 0
  · simpa only [cost, h, ↓reduceIte, mul_one] using
      (mul_le_mul_of_nonneg_left (probe_bound b).1 hr)
  · simp [probe, h, cost]

theorem dist_bound {x y : Point 2} (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) :
    ‖x - y‖ ≤ 2 * r := by
  rw [← sub_sub_sub_cancel_right x y o, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

theorem moment_cost {m x : Point 2} (hm : ‖m - o‖ ≤ r)
    (hx : ‖x - o‖ ≤ r) (b : Label) :
    ‖arm m (globalProbe x b)‖ ≤ 4 * cost r b := by
  have hr := (norm_nonneg _).trans hx
  rw [arm_globalProbe, moment]
  by_cases h : b.1 = 0
  · have hz : (probe b).2 = 0 := by simp [probe, h]
    rw [hz, zero_add]
    calc
      _ ≤ 2 * ‖(probe b).1‖ * ‖x - m‖ := cross_bound _ _
      _ ≤ 2 * ‖(probe b).1‖ * (2 * r) := by gcongr; exact dist_bound hx hm
      _ = 4 * (r * ‖(probe b).1‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cost_probe hr b) (by norm_num)
  · have hz : (probe b).1 = 0 := by simp [probe, h]
    simp only [hz, map_zero, LinearMap.zero_apply, add_zero, cost, h, ↓reduceIte]
    exact (probe_bound b).2.trans (by norm_num)

def Gauge (o : Point 2) (r D : ℝ) (X : Motion) : Prop :=
  ‖X.2‖ ≤ D ∧ ‖velocity X o‖ ≤ D * r

theorem velocity_smul (d : ℝ) (X : Motion) (z : Point 2) :
    velocity (d • X) z = d • velocity X z := by
  simp only [velocity, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]

theorem velocity_sub (X Y : Motion) (z : Point 2) :
    velocity (X - Y) z = velocity X z - velocity Y z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← velocity_add, sub_add_cancel]

namespace Gauge

variable {X Y : Motion} {E : ℝ}

theorem add (hX : Gauge o r D X) (hY : Gauge o r E Y) :
    Gauge o r (D + E) (X + Y) := by
  refine ⟨(norm_add_le X.2 Y.2).trans (add_le_add hX.1 hY.1), ?_⟩
  rw [velocity_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hX.2 hY.2)

theorem sub (hX : Gauge o r D X) (hY : Gauge o r E Y) :
    Gauge o r (D + E) (X - Y) := by
  refine ⟨(norm_sub_le X.2 Y.2).trans (add_le_add hX.1 hY.1), ?_⟩
  rw [velocity_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hX.2 hY.2)

theorem smul (hX : Gauge o r D X) (a : ℝ) : Gauge o r (|a| * D) (a • X) := by
  rw [Gauge, Prod.smul_snd, velocity_smul, norm_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hX.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left hX.2 (abs_nonneg _)⟩

theorem mono (hX : Gauge o r D X) (hr : 0 ≤ r) (hd : D ≤ E) : Gauge o r E X :=
  ⟨hX.1.trans hd, hX.2.trans (mul_le_mul_of_nonneg_right hd hr)⟩

theorem nonneg (hX : Gauge o r D X) : 0 ≤ D := (norm_nonneg _).trans hX.1

theorem at_site (hX : Gauge o r D X) {z : Point 2} (hz : ‖z - o‖ ≤ r) :
    ‖velocity X z‖ ≤ 3 * D * r := by
  have he : velocity X z = velocity X o + (z - o) ⨯₃ X.2 := by
    simp only [velocity, map_sub, LinearMap.sub_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hX.2 (cross_bound _ _)).trans ?_)
  have hD := hX.nonneg
  have hr := (norm_nonneg _).trans hz
  calc
    _ ≤ D * r + 2 * r * D := by gcongr; exact hX.1
    _ = _ := by ring

end Gauge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
