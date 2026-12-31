module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Convolution
import Mathlib.Tactic.Abel

/-! Small representatives pass through a bounded operator preserving
the exterior kernel. Transfer the private recurrence to its compressed
derivative only on the equivariant zero-sum part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Filter
open scoped Topology

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : Submodule ℝ E} {x y : ℕ → E}

theorem Small.congr (hy : Small N y) (h : ∀ n, x n - y n ∈ N) : Small N x := by
  obtain ⟨z,hz,he⟩ := hy
  exact ⟨z,hz,fun n => by simpa only [sub_add_sub_cancel] using N.add_mem (h n) (he n)⟩

theorem Small.add (hx : Small N x) (hy : Small N y) : Small N (fun n => x n + y n) := by
  obtain ⟨v,hv,hr⟩ := hx
  obtain ⟨w,hw,hs⟩ := hy
  refine ⟨fun n => v n + w n, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_add_le ..) (hv.add hw),fun n => ?_⟩
  rw [add_sub_add_comm]
  exact N.add_mem (hr n) (hs n)

theorem Small.map (hx : Small N x) (G : E →L[ℝ] V) {M : Submodule ℝ V}
    (h : ∀ v ∈ N, G v ∈ M) : Small M (fun n => G (x n)) := by
  obtain ⟨v,hv,hr⟩ := hx
  refine ⟨fun n => G (v n),Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => G.le_opNorm _) (hv.mul_left ‖G‖),fun n => ?_⟩
  rw [← map_sub]
  exact h _ (hr n)

theorem Small.limit (hx : Small N x) (G : E →L[ℝ] V)
    (h : ∀ v ∈ N, G v = 0) : Tendsto (fun n => G (x n)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hr⟩ := hx
  have he (n) : G (x n) = G (v n) := sub_eq_zero.mp (by rw [← map_sub]; exact h _ (hr n))
  simp only [he]
  simpa only [Function.comp_def,map_zero] using (G.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hv.tendsto_atTop_zero)

theorem transfer (A G : E →L[ℝ] E)
    (hG : Summable fun n : ℕ => ‖G^n‖)
    (hg : ∀ v ∈ N, G v ∈ N) (ha : ∀ v ∈ N, A v ∈ N)
    (hr : Small N (fun n => x (n+1) - A (x n)))
    (hp : Small N (fun n => x n - y n))
    (hy : ∀ n, A (y n) - G (y n) ∈ N) : Small N x := by
  apply small_of_forced G N x hG hg
  have hc := hp.map (A-G) (M := N) (fun v hv => N.sub_mem (ha v hv) (hg v hv))
  refine (hr.add hc).congr fun n => ?_
  rw [_root_.sub_apply,map_sub,map_sub]
  convert hy n using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
