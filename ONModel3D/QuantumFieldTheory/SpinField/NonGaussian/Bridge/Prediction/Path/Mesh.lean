module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Resolvent

/-! Compare evaluations at one mesh point with a continuous
strict upper bound on its entire next holding interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path

open Filter MeasureTheory
open scoped Topology ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {T F H : I → (I → ℝ) → ℝ} {q : I → ℝ}
open Clone (below single)

def mesh (m : ℕ) (n : I → ℕ) (i : I) : ℝ := (n i:ℝ) / m

variable {m : ℕ} {n : I → ℕ} {i : I}

omit [DecidableEq I] [Fintype I] in
theorem mesh_inside (hn : below m n) : mesh m n ∈ Set.Icc (0:I → ℝ) 1 := by
  constructor
  · intro j
    change 0 ≤ (n j:ℝ)/m
    positivity
  intro j
  change (n j:ℝ) / m ≤ 1
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hn j)

omit [Fintype I] in
theorem mesh_add (m : ℕ) (n : I → ℕ) (i : I) :
    mesh m (n+single i) = Function.update (mesh m n) i (mesh m n i + (m:ℝ)⁻¹) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,mesh,Pi.add_apply,single,Pi.single_eq_same,
      Nat.cast_add,Nat.cast_one,add_div,one_div]
  simp [Function.update_of_ne h,mesh,single,Pi.single_eq_of_ne h]

omit [Fintype I] in
theorem below_drop (h : below m (n+single i)) : below m n :=
  fun j => (Nat.le_add_right _ _).trans (h j)

omit [Fintype I] in
theorem shift_limit {M : ℕ → ℕ} {N : ℕ → I → ℕ} {y : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun k => mesh (M k) (N k)) atTop (𝓝 q))
    (hy : ∀ k, y k ∈ Set.Icc (mesh (M k) (N k) i)
      (mesh (M k) (N k) i + (M k:ℝ)⁻¹)) :
    Tendsto (fun k => Function.update (mesh (M k) (N k)) i (y k)) atTop (𝓝 q) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    have hl := tendsto_pi_nhds.mp hr i
    have hu := hl.add (show Tendsto (fun k => (M k:ℝ)⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun k => (hy k).1) (fun k => (hy k).2)
  simp only [Function.update_of_ne h]
  exact tendsto_pi_nhds.mp hr j

theorem mesh_compare {D : (I → ℝ) → ℝ} (hd : Continuous D)
    (Y : ℕ → (I → ℕ) → ℝ) (i : I)
    (h : ∀ (M : ℕ → ℕ) (N : ℕ → I → ℕ) (r : I → ℝ), Tendsto M atTop atTop →
      (∀ k, below (M k) (N k)) → r ∈ Set.Icc (0:I → ℝ) 1 →
      Tendsto (fun k => mesh (M k) (N k)) atTop (𝓝 r) →
      ∃ u, u < D r ∧ Tendsto (fun k => Y (M k) (N k)) atTop (𝓝 u)) :
    ∀ᶠ m : ℕ in atTop, ∀ n, below m n → ∀ y ∈ Set.Icc (mesh m n i)
      (mesh m n i + (m:ℝ)⁻¹), Y m n ≤ D (Function.update (mesh m n) i y) := by
  by_contra hn
  obtain ⟨M,hm,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hh
  choose N hN y hy he using hh
  obtain ⟨r,hr,φ,hφ,hl⟩ := (isCompact_Icc (a := (0:I → ℝ)) (b := 1)).tendsto_subseq
    (x := fun k => mesh (M k) (N k)) (fun k => mesh_inside (hN k))
  obtain ⟨u,hu,ht⟩ := h (M ∘ φ) (N ∘ φ) r (hm.comp hφ.tendsto_atTop) (fun k => hN (φ k)) hr hl
  have hx := shift_limit (M := M ∘ φ) (N := N ∘ φ) (y := y ∘ φ) (i := i)
    (hm.comp hφ.tendsto_atTop) hl (fun k => hy (φ k))
  exact hu.not_ge (le_of_tendsto_of_tendsto (hd.continuousAt.tendsto.comp hx)
    ht (Eventually.of_forall fun k => (he (φ k)).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path
end
