module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normal functionals on bounded measurable tables. Closure in the
operator norm follows by testing bounded pointwise null sequences.
This realizes local diagram measures without a reference density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Filter MeasureTheory Network
open scoped Topology

def normal (Ω : Type) [MeasurableSpace Ω] : Submodule ℝ (Table.Map Ω →L[ℝ] ℝ) where
  carrier := {L | ∀ (u : ℕ → Table.Map Ω) (C : ℝ), 0 ≤ C → (∀ n, ‖u n‖ ≤ C) →
    (∀ x, Tendsto (fun n => u n x) atTop (𝓝 0)) → Tendsto (fun n => L (u n)) atTop (𝓝 0)}
  zero_mem' := fun _ _ _ _ _ => tendsto_const_nhds
  add_mem' := by
    intro f g hf hg u C hC hu ht
    simpa only [zero_add,_root_.add_apply] using (hf u C hC hu ht).add (hg u C hC hu ht)
  smul_mem' := by
    intro a f hf u C hC hu ht
    simpa only [smul_zero,_root_.smul_apply] using (hf u C hC hu ht).const_smul a

abbrev N (Ω : Type) [MeasurableSpace Ω] := ↥(normal Ω)

namespace N

instance {Ω : Type} [MeasurableSpace Ω] : NormedAddCommGroup (N Ω) := (normal Ω).normedAddCommGroup

instance {Ω : Type} [MeasurableSpace Ω] : SeminormedAddCommGroup (N Ω) :=
  (normal Ω).normedAddCommGroup.toSeminormedAddCommGroup

instance {Ω : Type} [MeasurableSpace Ω] : NormedSpace ℝ (N Ω) := (normal Ω).normedSpace

variable {Ω : Type} [MeasurableSpace Ω]

theorem closed (Ω : Type) [MeasurableSpace Ω] :
    IsClosed (normal Ω : Set (Table.Map Ω →L[ℝ] ℝ)) := by
  apply closure_subset_iff_isClosed.mp
  intro L hL u C hC hu ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < C+1 := by positivity
  obtain ⟨D,hD,hd⟩ := Metric.mem_closure_iff.mp hL (ε/2/(C+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hc] at hd
  filter_upwards [Metric.tendsto_nhds.mp (hD u C hC hu ht) _ (half_pos hε)] with n hn
  have he : ‖(L-D) (u n)‖ ≤ ‖L-D‖ * (C+1) :=
    (L-D).le_of_opNorm_le_of_le le_rfl ((hu n).trans (le_add_of_nonneg_right zero_le_one))
  refine (dist_triangle _ (D (u n)) _).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_lt_add (he.trans_lt hd) hn).trans_eq (add_halves ε)

instance : CompleteSpace (N Ω) := (closed Ω).completeSpace_coe

def eval (Ω : Type) [MeasurableSpace Ω] : N Ω →L[ℝ] Table.Map Ω →L[ℝ] ℝ :=
  (normal Ω).subtypeL

theorem norm_eval_le (Ω : Type) [MeasurableSpace Ω] : ‖eval Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact le_rfl

@[ext] theorem ext {μ ν : N Ω} (h : ∀ f, eval Ω μ f = eval Ω ν f) : μ = ν :=
  Subtype.ext (ContinuousLinearMap.ext h)

def dirac (x : Ω) : N Ω := ⟨Table.eval x,fun _ _ _ _ hu => hu x⟩

@[simp] theorem eval_dirac (x : Ω) (f : Table.Map Ω) : eval Ω (dirac x) f = f x := rfl

theorem norm_dirac_le (x : Ω) : ‖dirac x‖ ≤ 1 := Table.eval_contract x

theorem bounded_convergence (μ : N Ω) {u : ℕ → Table.Map Ω} {C : ℝ} {f : Table.Map Ω}
    (hu : ∀ n, ‖u n‖ ≤ C) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => eval Ω μ (u n)) atTop (𝓝 (eval Ω μ f)) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hu 0)
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [← map_sub]
  apply μ.property _ (C + ‖f‖) (by positivity)
  · intro n
    exact (norm_sub_le _ _).trans (add_le_add_left (hu n) _)
  · intro x
    simpa only [sub_self] using! (ht x).sub (tendsto_const_nhds (x := f x))

end N
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
