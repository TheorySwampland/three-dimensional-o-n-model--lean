module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Perturb
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Shift

/-! # Recognizing positive-time evolution at rounded lattice times -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter Complex
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (U : Ultrafilter ι)

theorem operator_limit {A B : operators E}
    (h : Tendsto (fun i => ‖A.val i-B.val i‖) U (𝓝 0)) :
    operator U A = operator U B := by
  apply operator_ext
  intro x
  rw [operator_vector,operator_vector,← sub_eq_zero,← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (norm_vector U _) ?_
  have he := h.mul (norm_vector U x)
  rw [zero_mul] at he
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
    (A.val i-B.val i).le_opNorm (x.val i)) he

namespace Flow

variable [∀ i, CompleteSpace (E i)] (D : Flow E)

theorem power_time (i : ι) (z : ℂ) (m : ℕ) :
    D.T i (m • z) = D.T i z ^ m := by
  induction m with
  | zero => rw [zero_smul,D.unit,pow_zero]
  | succ m ih => rw [succ_nsmul,D.sum,ih,pow_succ]

theorem power_heat (i : ι) (r : ℝ) (m : ℕ) :
    D.T i (((m*r⁻¹:ℝ) : ℂ)*I) = D.T i (((r⁻¹:ℝ) : ℂ)*I) ^ m := by
  rw [← D.power_time,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

theorem round {t : ℝ} (ht : 0 < t) {u : ι → ℝ} (hu : Tendsto u U (𝓝 t)) :
    Tendsto (fun i => ‖D.T i (t*I)-D.T i (u i*I)‖) U (𝓝 0) := by
  have he := ((hu.const_sub t).norm).const_mul (2/(t/2))
  rw [sub_self,norm_zero,mul_zero] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hu.eventually (le_mem_nhds (half_lt_self ht))] with i hi
  have hb := Arc.interior_bound (D.entire i) (D.bound i) (half_pos ht)
    (z := t*I) (w := u i*I) (by simpa using (half_lt_self ht).le) (by simpa using hi)
  rw [← sub_mul,norm_mul,norm_I,mul_one,← ofReal_sub,norm_real] at hb
  exact hb

theorem evolution_power {r e : ι → ℝ} (hr : ∀ i, 0 < r i) (he : ∀ i, 0 < e i)
    (A : ∀ i, E i →L[ℂ] E i) (ha : ∀ i, ‖A i‖ ≤ 1)
    (hs : ∀ i, D.T i (((r i)⁻¹:ℝ)*I) =
      (((1+e i)⁻¹:ℝ) : ℂ) • (A i + (e i:ℂ) • 1))
    {t : ℝ} (ht : 0 < t) {m : ι → ℕ}
    (hm : Tendsto (fun i => (m i:ℝ)*(r i)⁻¹) U (𝓝 t))
    (hp : Tendsto (fun i => (m i:ℝ)*(e i*2)) U (𝓝 0))
    {X : operators E} (hx : ∀ i, X.val i = A i ^ m i) :
    D.evolution U (t*I) = operator U X := by
  apply operator_limit
  have hb := (D.round U ht hm).add hp
  rw [add_zero] at hb
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hb
  rw [D.time_apply (show 0 ≤ ((t:ℂ)*I).im by simpa using ht.le),hx]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.T i (((m i:ℝ)*(r i)⁻¹:ℝ)*I)) _).trans
    (add_le_add le_rfl ?_)
  rw [D.power_heat]
  refine Energy.pow_error (D.bound i _ ?_) (ha i) ?_ (m i)
  · simpa using (inv_pos.mpr (hr i)).le
  · rw [hs]
    exact Energy.regularize_error (ha i) (he i)

end Flow
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
end
