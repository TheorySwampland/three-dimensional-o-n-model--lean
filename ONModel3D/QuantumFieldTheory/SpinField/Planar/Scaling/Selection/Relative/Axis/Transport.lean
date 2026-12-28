module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis.Step
public import UniqueCFT.Analysis.Rigidity.Arc.Banach
public import UniqueCFT.Analysis.Rigidity.Ward.Reciprocity

/-! From the generator to the discrete step. The finite pairings
may diverge. Only the difference of the two infinitesimal insertions
has to tend to zero after scalar projection. Nilpotence allows the
whole time step to be recovered by a finite polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Axis

open Filter Module Terminal
open UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (Jet inducedGroup inducedSpace inducedComplete)
open scoped Topology

section General

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : ℕ → E →ₗ[ℝ] E →ₗ[ℝ] V)
    (D : E →L[ℝ] E) (L : Dual ℂ V)

omit [IsScalarTower ℝ ℂ V] in
private theorem transfer_power
    (h : ∀ u v, Tendsto (fun s => L (H s (D u) v - H s u (D v))) atTop (𝓝 0))
    (u v : E) (k : ℕ) :
    Tendsto (fun s => L (H s ((D^k) u) v - H s u ((D^k) v))) atTop (𝓝 0) := by
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero,one_apply_eq_self,sub_self,map_zero]
    exact tendsto_const_nhds
  | succ k ih =>
    have he := (ih (D u) v).add (h u ((D^k) v))
    rw [add_zero] at he
    refine he.congr fun s => ?_
    rw [← map_add,sub_add_sub_cancel]
    have h₁ : (D^(k+1)) u = (D^k) (D u) := by rw [pow_succ,mul_apply_eq_comp]
    have h₂ : (D^(k+1)) v = D ((D^k) v) := by rw [pow_succ',mul_apply_eq_comp]
    rw [h₁,h₂]

private theorem transfer_flow (hn : IsNilpotent D)
    (h : ∀ u v, Tendsto (fun s => L (H s (D u) v - H s u (D v))) atTop (𝓝 0))
    (τ : ℝ) (u v : E) :
    Tendsto (fun s => L (H s (Ward.flow D τ u) v - H s u (Ward.flow D τ v))) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := hn
  let c := fun i : ℕ => (i.factorial:ℝ)⁻¹ * τ^i
  have ht := tendsto_finsetSum (Finset.range m) fun i _ =>
    (transfer_power H D L h u v i).const_smul (c i)
  simp only [smul_zero,Finset.sum_const_zero] at ht
  refine ht.congr fun s => ?_
  rw [Ward.flow_polynomial hm]
  simp only [sum_apply,smul_apply,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sub,Finset.sum_sub_distrib,
    LinearMap.map_smul_of_tower,smul_sub,c]

end General

variable {ι : Type} [Fintype ι] {n : ℕ}

def rate (τ : ℝ) (U : Operator ι n) : Module.End ℝ (Column ι n) :=
  let _ := inducedGroup (Column ι n)
  let _ := inducedSpace (Column ι n)
  (Ward.generator τ (n+1) (U.restrictScalars ℝ).toContinuousLinearMap).toLinearMap

def Along (τ : ℝ) (U : Operator ι n) (G : ℕ → ι → ι → Jet ℂ n) : Prop :=
  ∀ u v, ∀ L : Dual ℂ (Jet ℂ n),
    Tendsto (fun s => L (pair (G s) (rate τ U u) v - pair (G s) u (rate τ U v)))
      atTop (𝓝 0)

variable {τ : ℝ} {U : Operator ι n} {G : ℕ → ι → ι → Jet ℂ n}

theorem Along.transfer (h : Along τ U G) (ht : τ ≠ 0) (hn : (U-1)^(n+1) = 0)
    (u v : Column ι n) (L : Dual ℂ (Jet ℂ n)) :
    Tendsto (fun s => L (pair (G s) (U u) v - pair (G s) u (U v))) atTop (𝓝 0) := by
  let _ := inducedGroup (Column ι n)
  let _ := inducedSpace (Column ι n)
  let _ := inducedComplete (Column ι n)
  let R := (U.restrictScalars ℝ).toContinuousLinearMap
  have hp (j : ℕ) (x : Column ι n) : ((R-1)^j) x = ((U-1)^j) x := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ' (R-1) j,pow_succ' (U-1),mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  have hz : (R-1)^(n+1) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hp,hn,LinearMap.zero_apply,zero_apply]
  have he := transfer_flow (fun s => pair (G s)) (Ward.generator τ (n+1) R) L
    (Ward.generator_nilpotent hz) (fun a b => h a b L) τ u v
  rw [Ward.generator_step ht hz] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Axis
end
