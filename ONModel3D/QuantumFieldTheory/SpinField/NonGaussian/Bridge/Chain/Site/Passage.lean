module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Factor

/-! At the selected sites the alternating series behind every operator converges to its own scaled value times one common exponential factor. Shifting the number of single insertions only multiplies the limit by the value of one chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {U : Ultrafilter ι} {A : ι → Place P} {C : P → ℝ} {D : ℝ} {n : ℕ} {c : ℝ}
  {a ψ b : ∀ i, (A i).I → ℝ}

/-- The scaled values of all chains behind the operator k. -/
def table (A : Place P) (a ψ b : A.I → ℝ) (u : ℝ) (k : Kernel A.I) (s : ℕ × ℕ) : ℝ :=
  u * nu A.graph (act k (chains A.graph a ψ b s.1 s.2))

/-- The scaled value of the operator k on the vacuum. -/
def worth (A : Place P) (u : ℝ) (k : Kernel A.I) : ℝ := u * nu A.graph (act k (Z A.graph))

namespace Within

/-- A uniform geometric bound on all chains at all smaller radii. -/
theorem chains_cap (h : Within A n c a ψ b) (hA : Regular A C D U) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ ∀ᶠ i in U, ∀ α m, Below (A i).graph
      (chains (A i).graph (a i) (ψ i) (b i) α m) (ENNReal.ofReal (X^α * Y^m)) := by
  have hc := zero_le_one.trans h.one
  obtain ⟨B,hB⟩ := hA.peak_bound n 0 1
  refine ⟨c^2,c^3*max B 0,by positivity,by positivity,hB.mono fun i hi => ?_⟩
  have hZ := measurable_Z (A i).graph
  have h₁ : Capped (A i).graph (mix (A i).graph (b i) (a i)) (ENNReal.ofReal (c^2)) :=
    fun r hr hu => by
      refine (chain_scale hc (h.b_le i) (h.a_le i) hZ hr).trans ?_
      rw [ENNReal.ofReal_pow hc]
      exact mul_le_mul_right ((le_add_right le_rfl).trans_eq ((A i).one_chain n hr hu)) _
  have h₂ : Capped (A i).graph (arm (A i).graph (b i) (ψ i) (b i))
      (ENNReal.ofReal (c^3*max B 0)) := fun r hr hu => by
    refine (mark_scale hc (h.b_le i) (h.ψ_le i) hZ hr).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hc,mul_assoc]
    refine mul_le_mul_right ?_ _
    refine ((le_add_right le_rfl).trans_eq (chains_gap (A i).graph (a := (A i).w)
      (ψ := (A i).marks n) (b := (A i).w) (α := 0) (m := 1) hr hu)).trans ?_
    exact mul_le_mul_left (hi.trans (ENNReal.ofReal_le_ofReal (le_max_left ..))) _
  intro α m
  induction α with
  | zero =>
    induction m with
    | zero => intro r _ _; rw [pow_zero,pow_zero,mul_one,ENNReal.ofReal_one,one_mul]; exact le_rfl
    | succ m ih =>
      rw [← chains_right,pow_succ (c^3*max B 0) m,← mul_assoc,ENNReal.ofReal_mul (by positivity)]
      exact h₂.act ih
  | succ α ih =>
    rw [← chains_left,pow_succ (c^2) α,mul_right_comm,ENNReal.ofReal_mul (by positivity)]
    exact h₁.act ih

/-- Limits and majorants of the scaled values behind a sequence of operators. -/
theorem table_limit (h : Within A n c a ψ b) (hA : Regular A C D U) {v μ κ : ℝ}
    (hv : Tendsto (fun i => nu (A i).graph (act (mix (A i).graph (b i) (a i)) (Z (A i).graph)))
      U (𝓝 v))
    (hμ : Tendsto (fun i => nu (A i).graph (act (arm (A i).graph (b i) (ψ i) (b i)) (Z (A i).graph)))
      U (𝓝 μ)) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {k : ∀ i, Kernel (A i).I}
    (hk : ∀ i, Tame (A i).graph (k i))
    (he : ∀ α m, Tendsto (fun i => u i * nu (A i).graph
      (act (k i) (gap (A i).graph (a i) (ψ i) (b i) α m))) U (𝓝 0))
    (hκ : Tendsto (fun i => worth (A i) (u i) (k i)) U (𝓝 κ)) :
    (∀ s : ℕ × ℕ, Tendsto (fun i => table (A i) (a i) (ψ i) (b i) (u i) (k i) s) U
      (𝓝 (κ * (v^s.1 * μ^s.2)))) ∧
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ ∀ᶠ i in U, ∀ s, |table (A i) (a i) (ψ i) (b i) (u i) (k i) s| ≤
      (κ+1) * (X^s.1 * Y^s.2) := by
  constructor
  · intro s
    have hh := ((h.chains_limit hA hv hμ s.1 s.2).mul hκ).sub (he s.1 s.2)
    rw [sub_zero,mul_comm] at hh
    refine hh.congr fun i => ?_
    have := split_gap (hk i) (a i) (ψ i) (b i) s.1 s.2
    rw [table,worth]
    linear_combination -(u i) * this
  · obtain ⟨X,Y,hX,hY,hh⟩ := h.chains_cap hA
    refine ⟨X,Y,hX,hY,?_⟩
    filter_upwards [hh,hκ.eventually_lt_const (lt_add_one κ)] with i hi hw s
    have hz : 0 ≤ X^s.1 * Y^s.2 := by positivity
    have h₁ : nu (A i).graph (act (k i) (chains (A i).graph (a i) (ψ i) (b i) s.1 s.2)) ≤
        X^s.1 * Y^s.2 * nu (A i).graph (act (k i) (Z (A i).graph)) := by
      have h₂ := Marks.below (k i) zero_le_one fun r hr hu => hi s.1 s.2 r hr hu
      rw [act_scale _ (measurable_Z _)] at h₂
      have ht : act (k i) (Z (A i).graph) 1 / Z (A i).graph 1 ≠ ∞ := by
        obtain ⟨d,hd,hh⟩ := hk i
        exact hh.top hd
      have h₃ := ENNReal.toReal_mono (by
        rw [mul_div_assoc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht)
        (ENNReal.div_le_div_right h₂ (Z (A i).graph 1))
      rw [mul_div_assoc,ENNReal.toReal_mul,ENNReal.toReal_ofReal hz] at h₃
      exact h₃
    rw [table,abs_of_nonneg (mul_nonneg (hu i) nu_nonneg)]
    refine (mul_le_mul_of_nonneg_left h₁ (hu i)).trans ?_
    rw [mul_left_comm,mul_comm (κ+1)]
    exact mul_le_mul_of_nonneg_left hw.le hz

/-- The two alternating series behind an operator, with and without one more single insertion. -/
theorem tide_limit (h : Within A n c a ψ b) (hA : Regular A C D U) {v μ κ : ℝ}
    (hv : Tendsto (fun i => nu (A i).graph (act (mix (A i).graph (b i) (a i)) (Z (A i).graph)))
      U (𝓝 v))
    (hμ : Tendsto (fun i => nu (A i).graph (act (arm (A i).graph (b i) (ψ i) (b i)) (Z (A i).graph)))
      U (𝓝 μ)) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {k : ∀ i, Kernel (A i).I}
    (hk : ∀ i, Tame (A i).graph (k i))
    (he : ∀ α m, Tendsto (fun i => u i * nu (A i).graph
      (act (k i) (gap (A i).graph (a i) (ψ i) (b i) α m))) U (𝓝 0))
    (hκ : Tendsto (fun i => worth (A i) (u i) (k i)) U (𝓝 κ)) (x p : ℝ) :
    Tendsto (fun i => tide x p (table (A i) (a i) (ψ i) (b i) (u i) (k i))) U
      (𝓝 (κ * calm x p v μ)) ∧
    Tendsto (fun i => tide x p fun s => table (A i) (a i) (ψ i) (b i) (u i) (k i) (s.1+1,s.2)) U
      (𝓝 (κ * v * calm x p v μ)) := by
  obtain ⟨h₁,X,Y,hX,hY,h₂⟩ := h.table_limit hA hv hμ hu hk he hκ
  refine ⟨tide_tendsto x p hX hY h₂ h₁,tide_tendsto x p hX hY (D := (κ+1)*X) ?_ fun s => ?_⟩
  · exact h₂.mono fun i hi s => (hi (s.1+1,s.2)).trans_eq (by rw [pow_succ]; ring)
  · have := h₁ (s.1+1,s.2)
    rwa [pow_succ,show κ*(v^s.1*v*μ^s.2) = κ*v*(v^s.1*μ^s.2) by ring] at this

end Within

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
