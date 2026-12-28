module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Mild
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localize the Green inverse to fixed rows under arbitrarily small exponential growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Real Meet.Green Meet.Trajectory
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ C K : ℝ} {l : Filter ι} {z z' : ι → ℤ → H}
    {A : ℤ → H × H × H →L[ℝ] G} {P : H →L[ℝ] X}

/-- Convergence of each fixed row suffices. Choose the finite segment from
the error tolerance and let the visit approach its limit only afterwards. -/
theorem pin (h : Inverse A P γ C) (hγ : 0 < γ) (hK : 0 ≤ K)
    (ha : ∀ i, ‖A i‖ ≤ K) (hb : Mild l z)
    (hc : Tendsto (fun s => P (z s 0)) l (𝓝 0))
    (hr : ∀ i, Tendsto (fun s => A i (neighbors (z s) i)) l (𝓝 0)) (j : ℤ) :
    Tendsto (fun s => z s j) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB,hz⟩ := hb _ (half_pos hγ)
  let e := fun n : ℕ => exp (-((γ/2)*n))
  have he : Tendsto e atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hγ))
  have ht := ((he.add (he.const_mul (K*B))).const_mul (2*C)).mul_const (discount γ j)
  simp only [mul_zero,add_zero,zero_mul] at ht
  obtain ⟨n,hn,he'⟩ := ((eventually_ge_atTop j.natAbs).and (ht.eventually_lt_const hε)).exists
  have h₀ : ‖(0:G)‖ < e n := by rw [norm_zero]; exact exp_pos _
  have h₁ : ‖(0:X)‖ < e n := by rw [norm_zero]; exact exp_pos _
  have hu : ∀ᶠ s in l, ∀ i ∈ Finset.Icc (-(n:ℤ)) n,
      ‖A i (neighbors (z s) i)‖ ≤ e n :=
    (eventually_all_finset _).mpr fun i _ => (hr i).norm.eventually_le_const h₀
  filter_upwards [hz,hc.norm.eventually_le_const h₁,hu] with s hs hpin hrow
  have hseg : Segment A A P n (z s) (B * exp (γ/2*n)) (e n) 0 := by
    refine ⟨fun i hi => (hs i).trans ?_,hpin,fun i hi => hrow i ?_,by simp⟩
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (half_pos hγ).le)) hB
    rw [Finset.mem_Icc]
    omega
  rw [dist_zero_right]
  refine (h.interior hγ.le hK le_rfl ha (by norm_num) hseg hn).trans_lt ?_
  rw [show K * (B * exp (γ/2*n)) * exp (-γ*n) = K * B * e n by
    rw [mul_assoc K, mul_assoc B, ← exp_add, mul_assoc K B]
    unfold e
    ring_nf]
  exact he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
