module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Triangle

/-! Balance the three positive terms by scaling each profile by the opposite
kernel, with a positive perturbation before passing to a limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open Filter
open scoped Topology

theorem balance {a b c m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t →
      96 * ((r*s*t)^2 * m) ≤ (4 * (r*s*a) + 2 * (r*t*b) + 2 * (s*t*c)) ^ 3) :
    m ≤ 9/2 * a * b * c := by
  have ht : Tendsto (fun ε => 9/2 * (a+ε) * (b+ε) * (c+ε)) (𝓝[>] (0:ℝ)) (𝓝 (9/2 * a * b * c)) := by
    simpa only [add_zero] using ((show Continuous (fun ε => 9/2 * (a+ε) * (b+ε) * (c+ε))
      by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let A := a + ε
  let B := b + ε
  let D := c + ε
  have hA : 0 < A := add_pos_of_nonneg_of_pos ha hε
  have hB : 0 < B := add_pos_of_nonneg_of_pos hb hε
  have hD : 0 < D := add_pos_of_nonneg_of_pos hc hε
  have ha' : a ≤ A := le_add_of_nonneg_right hε.le
  have hb' : b ≤ B := le_add_of_nonneg_right hε.le
  have hc' : c ≤ D := le_add_of_nonneg_right hε.le
  have hm := h D B (2*A) hD.le hB.le (by positivity)
  rw [← mul_assoc] at hm
  refine le_of_mul_le_mul_left (hm.trans ?_) (by positivity)
  calc
    _ ≤ (4 * (D*B*A) + 2 * (D*(2*A)*B) + 2 * (B*(2*A)*D)) ^ 3 := by gcongr
    _ = 96 * (D*B*(2*A))^2 * (9/2 * A * B * D) := by ring

namespace Triple

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] (G : Triple N V E)
  {P Q R : V → ℝ}

/-- The triangle of three specified pairings in the original field. -/
theorem bound (hp : 0 ≤ P) (hq : 0 ≤ Q) (hr : 0 ≤ R) :
    G.triangle P Q R ≤ 9/2 * G.kernel P Q * G.kernel P R * G.kernel Q R := by
  refine balance (G.kernel_nonneg hp hq) (G.kernel_nonneg hp hr) (G.kernel_nonneg hq hr)
    fun r s t h1 h2 h3 => ?_
  have h := G.triangle_le (smul_nonneg h1 hp) (smul_nonneg h2 hq) (smul_nonneg h3 hr)
  rwa [G.triangle_scale, G.kernel_scale, G.kernel_scale, G.kernel_scale] at h

end Triple

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
