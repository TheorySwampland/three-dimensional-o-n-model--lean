module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Direction

/-! Build the finite columns and matrix kernels with common estimates. Different vanishing orders can be aligned before addition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

namespace Across

theorem add {g : V → ℝ → E} (hf : Across δ f) (hg : Across δ g) :
    Across δ (fun i t => f i t + g i t) := by
  obtain ⟨m,a,ha,he⟩ := hf.lift
  obtain ⟨n,b,hb,hd⟩ := hg.lift
  have ht : AnalyticAt ℝ (fun z : ℝ × B => z.1) 0 := analyticAt_fst
  refine ⟨fun i => (hf.analytic i).add (hg.analytic i),m+n,
    fun z => z.1^n • a z + z.1^m • b z,((ht.pow n).smul ha).add ((ht.pow m).smul hb),
    fun i t => ?_⟩
  dsimp only
  rw [he,hd,smul_smul,smul_smul,pow_add,smul_add,mul_comm (t^n)]

theorem neg (hf : Across δ f) : Across δ (fun i t => -f i t) :=
  hf.linear (-ContinuousLinearMap.id ℝ E)

theorem smul {a : V → ℝ → ℝ} (ha : Across δ a) (hf : Across δ f) :
    Across δ (fun i t => a i t • f i t) :=
  ha.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

theorem mul {a b : V → ℝ → ℝ} (ha : Across δ a) (hb : Across δ b) :
    Across δ (fun i t => a i t * b i t) := ha.smul hb

theorem sum {ι : Type} {u : ι → V → ℝ → E} (s : Finset ι)
    (h : ∀ j ∈ s, Across δ (u j)) : Across δ (fun i t => ∑ j ∈ s, u j i t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const δ (0:E)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem pi {ι : Type} [Fintype ι] {u : V → ℝ → ι → E}
    (h : ∀ j, Across δ (fun i t => u i t j)) : Across δ u := by
  let e (j : ι) := ContinuousLinearMap.single ℝ (fun _ : ι => E) j
  have hh := sum (u := fun j i t => e j (u i t j)) Finset.univ
    (fun j _ => (h j).linear (e j))
  convert hh using 1
  funext i t
  exact (LinearMap.sum_single_apply (fun _ : ι => E) (u i t)).symm

theorem proj {ι : Type} [Fintype ι] {u : V → ℝ → ι → E} (h : Across δ u) (j : ι) :
    Across δ (fun i t => u i t j) :=
  h.linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) j)

end Across

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
