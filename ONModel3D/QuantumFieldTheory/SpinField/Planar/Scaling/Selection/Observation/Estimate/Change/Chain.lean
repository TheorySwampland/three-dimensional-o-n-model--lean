module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Uniform

/-! # Iterate the adjacent comparison on the chosen report schedule -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)

variable {ν : Law} {U : Network} {g : ℕ → ℝ} {α κ A C γ c H p G τ δ T : ℝ}
    {n m L : ℕ}

/-- Comparison only on the actual integer schedule. -/
def Steps (U : Network) (g : ℕ → ℝ) (A : ℝ) : Prop :=
  ∃ δ G τ : ℝ, 0 < δ ∧ 0 < G ∧ 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ m → m ≤ 2*n → Nearby U g A δ G τ n m

theorem Uniform.steps (h : Uniform ν U A C γ c H p) (hp : Parameters α κ)
    (hr : RootBound ν U (reportScale α κ) A C γ c H p) :
    Steps U (reportScale α κ) A := by
  obtain ⟨δ,G,τ,M,hδ,hG,hτ,_,hb⟩ := h
  have ht := (reportScale_bound hp.alpha hp.kappa).tendsto_zero.eventually_le_const hτ
  refine ⟨δ,G,τ,hδ,hG,hτ,?_⟩
  filter_upwards [hr,hp.adjacent,eventually_forall_ge_atTop.mpr
    ((hp.length.eventually_ge_atTop M).and ht)] with n hn ha hg m hm hm'
  exact hb n m _ (ha m hm hm') (hg m hm).1 (hg m hm).2 (hn m hm hm')

/-- A comparison at every adjacent pair gives a comparison up to any
fixed factor, without moving the terminal prediction wall. -/
private theorem count {f : ℕ → Raw} {Z : ℝ} (hZ : 0 ≤ Z)
    (hn : n ≤ m) (hf : ∀ i ≥ n, TensorData (f i))
    (hs : ∀ i ≥ n, ∀ j ∈ Set.Icc i m, j ≤ 2*i → total (f j - f i) L ≤ Z)
    (k : ℕ) (hk : 1 ≤ k) (hc : m ≤ k*n) :
    total (f m - f n) L ≤ k * Z := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases h : m ≤ 2*n
    · exact (hs n le_rfl m ⟨hn,le_rfl⟩ h).trans
        (le_mul_of_one_le_left hZ (by exact_mod_cast hk))
    have hk' : 1 ≤ k := by
      by_contra! he
      rw [show k = 0 by omega,zero_add,one_mul] at hc
      omega
    have hr : m ≤ k*(2*n) := by
      rw [mul_left_comm]
      exact hc.trans (by rw [Nat.succ_mul]; have := Nat.le_mul_of_pos_left n hk'; omega)
    have hl : n ≤ 2*n := by omega
    have ht := ih (by omega : 2*n ≤ m) (fun i hi => hf i (hl.trans hi))
      (fun i hi => hs i (hl.trans hi)) hk' hr
    refine ((hf m hn).total_chain (hf _ hl) (hf n le_rfl) L).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ht (hs n le_rfl _ ⟨hl,by omega⟩ le_rfl)

theorem chain (hp : Parameters α κ) (hδ : 0 < δ) (hG : 0 < G)
    (hn' : 0 < n) (hn : n ≤ m)
    (hf : ∀ i ≥ n, TensorData (reading U (reportScale α κ) A i))
    (hs : ∀ i ≥ n, ∀ j : ℕ, i ≤ j → j ≤ 2*i → Nearby U (reportScale α κ) A δ G τ i j)
    (hT : 1 ≤ T) (hm : (m:ℝ) ≤ T*n)
    (hL : (L:ℝ) ≤ T*n) (hL' : (m:ℝ) ≤ T*L) (hsmall : T * reportScale α κ n ^ δ ≤ τ) :
    total (reading U (reportScale α κ) A m - reading U (reportScale α κ) A n) L ≤
      2 * G * T^28 * reportScale α κ n ^ δ := by
  have ht := zero_lt_one.trans_le hT
  have hα := reportScale_pos α κ n
  have hk : 1 ≤ ⌈T⌉₊ := Nat.ceil_pos.mpr ht
  have hk' : m ≤ ⌈T⌉₊ * n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact hm.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil T) (Nat.cast_nonneg _))
  let Z := G * T^27 * reportScale α κ n ^ δ
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine (count hZ hn hf ?_ _ hk hk').trans ?_
  swap
  · have hle : (⌈T⌉₊ : ℝ) ≤ 2*T := by linarith only [hT,Nat.ceil_lt_add_one ht.le]
    exact (mul_le_mul_of_nonneg_right hle hZ).trans_eq (by unfold Z; ring)
  intro i hi j hj hj'
  have hn'' := hi.trans hj.1
  have hr := Real.rpow_le_rpow (reportScale_pos α κ j).le
    (decreasing hp.alpha hp.kappa hn' hn'') hδ.le
  have h₁ := hL.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn'') ht.le)
  have h₂ := (Nat.cast_le.mpr hj.2).trans hL'
  exact (hs i hi j hj.1 hj' L T hT h₁ h₂
    ((mul_le_mul_of_nonneg_left hr ht.le).trans hsmall)).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
