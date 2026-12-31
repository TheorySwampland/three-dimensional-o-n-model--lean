module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The target pressure has no contribution of order one. Apply
spin reversal to its tangent before multiplying by the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {s : ∀ j, State (V j)} {g : ∀ j, V j →L[ℝ] V j}
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

theorem target_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : State E} {a t : ℝ} {G : E →L[ℝ] E} {P : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (h : x.Parity G) (hc : x.Control r C t a)
    (hp : Transfer 0 G (.id ℝ ℝ) P D r C L)
    (ht : 0 ≤ t) (hr : (2*C+1)*t ≤ r) :
    |P x.Y| ≤ (L*C + C^3)*t^2 := by
  have hz : D 0 x.y = -(D 0 x.y) :=
    Tuning.odd (G := .id ℝ ℝ)
      (hp.regular.first 0 (by simpa using add_nonneg hp.regular.radius hp.regular.radius))
      hp.zero (map_zero _) h.source
  have hy := hp.regular.taylor (B := 0) (by simpa using hp.regular.radius)
    hc.target (by linarith [mul_nonneg hp.regular.nonneg ht])
  simp only [remainder,zero_add,hp.normalized,sub_zero] at hy
  have he := ((D 0).le_opNorm (x.Y-x.y)).trans
    (mul_le_mul hp.linear hc.higher (norm_nonneg _) ((norm_nonneg _).trans hp.linear))
  rw [map_sub,show D 0 x.y = 0 by linarith,sub_zero] at he
  rw [← Real.norm_eq_abs]
  exact (norm_le_norm_sub_add _ (D 0 x.Y)).trans
    ((add_le_add hy he).trans_eq (by ring))

theorem counted (h : Trajectory s g m r C L H u ρ ε)
    (hb : Bounds r C L H u ρ ε) (hj : j ≤ m)
    {n : ℕ} (hN : 0 ≤ N) (hs : 0 ≤ b) (hn : (n:ℝ) ≤ N*b^(m-j))
    {P : V j → ℝ} {D : V j → V j →L[ℝ] ℝ}
    (hp : Transfer 0 (g j) (.id ℝ ℝ) P D r C L) :
    |(n:ℝ) * P (s j).Y| ≤ (N*(L*C+C^3)*ε^2) * (b*u^2)^(m-j) := by
  have hq : 0 ≤ size ε u m j := mul_nonneg hb.amplitude (pow_nonneg hb.source _)
  have ht := target_bound (h.sign hj) (h.control j hj) hp hq (hb.small_at m j).1
  rw [abs_mul,Nat.abs_cast]
  refine (mul_le_mul hn ht (abs_nonneg _) (mul_nonneg hN (pow_nonneg hs _))).trans_eq ?_
  unfold size
  rw [mul_pow,mul_pow b,← pow_mul,← pow_mul,Nat.mul_comm 2 (m-j)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
