module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Dominant

/-! Solve a prepared centered family using strictly smaller normal
orders in the same parameter dimension. No regularity is assumed
of the visits beyond convergence to the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter UniqueCFT.Rigidity
open scoped Topology

def Regular (k m : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι], Fintype.card ι = k →
    ∀ {D : (ι → ℝ) → ℝ}, Prepared D →
    ∀ {f : (ι → ℝ) × ℝ → ℝ}, AnalyticAt ℝ f 0 → Hadamard.coeff f m 0 ≠ 0 →
      Resolves (fun z : (ι → ℝ) × ℝ => D z.1 * f z)

variable {ι : Type} [Fintype ι] {m k : ℕ} {a : ι →₀ ℕ}
    {f : (ι → ℝ) × ℝ → ℝ} {D : (ι → ℝ) → ℝ}
    {x : ℕ → ι → ℝ} {t : ℕ → ℝ} (F : Form m a f)

include F in
theorem Form.inner (hD : Prepared D) (hx : Tendsto x atTop (𝓝 0)) (h : Inner a x t)
    (hk : Fintype.card ι = k) (ih : ∀ j ≤ m, Regular k j) :
    Solved (fun z : (ι → ℝ) × ℝ => D z.1 * f z) (fun n => (x n,t n)) := by
  obtain ⟨r,c,hr,he⟩ := h
  have ht : Tendsto (fun n => r n - c) atTop (𝓝 0) := by
    simpa only [sub_self] using hr.sub_const c
  have hp : Pull (fun n => (x n,t n)) (fun n => (x n,r n-c)) (angular a c) id := by
    refine ⟨tendsto_id,hx.prodMk_nhds ht,analytic_angular _ _,F.angular_zero c,?_⟩
    filter_upwards [he] with n hn
    simp only [angular,id_eq,add_sub_cancel,hn]
  apply hp.solve rfl
  obtain ⟨j,hj,hf⟩ := F.decrease c
  have hg := ih j hj hk (hD.mul ((Prepared.mono a).pow (m+1))) (F.analytic_next c) hf
  apply (hg _ hp.near).congr
  filter_upwards [F.inner_eq c] with z hz
  change D z.1 * (f ∘ angular a c) z = D z.1 * _ * _
  rw [hz,mul_assoc]

include F in
theorem Form.resolve (hD : Prepared D) (hk : Fintype.card ι = k) (ih : ∀ j ≤ m, Regular k j) :
    Resolves (fun z : (ι → ℝ) × ℝ => D z.1 * f z) := by
  classical
  intro z hz
  have hx : Tendsto (fun n => (z n).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hz
  have ht : Tendsto (fun n => (z n).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hz
  obtain ⟨σ,hσ,h⟩ := sector hx ht a
  have hp : Pull z (z ∘ σ) id σ := ⟨hσ,hz.comp hσ,analyticAt_id,rfl,Eventually.of_forall fun _ => rfl⟩
  apply hp.solve rfl
  rcases h with h|⟨u,hc⟩
  · exact F.inner hD (hx.comp hσ) h hk ih
  exact F.outer u hD (hx.comp hσ) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
