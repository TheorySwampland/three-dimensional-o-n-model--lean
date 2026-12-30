module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Decay

/-! A bounded remainder on each residue class is bounded on the full sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period.Magnetic.Germ (WeakBound)

variable {J : Type} [CommRing J] [Algebra ℝ J] {x : ℕ → J}

theorem weak_comp (h : WeakBound x) (f : ℕ → ℕ) : WeakBound (x ∘ f) := by
  intro μ
  obtain ⟨C,hc⟩ := h μ
  exact ⟨C,fun n => hc (f n)⟩

theorem weak_scale (a : ℝ) (h : WeakBound x) : WeakBound (fun n => a • x n) := by
  intro μ
  obtain ⟨C,hc⟩ := h μ
  refine ⟨|a| * C,fun n => ?_⟩
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hc n) (abs_nonneg _)

theorem weak_residue {p : ℕ} (hp : 0 < p)
    (h : ∀ j : Fin p, WeakBound (fun n => x (p*n+j.val))) : WeakBound x := by
  intro μ
  choose C hC using fun j => h j μ
  have hc (j : Fin p) := (abs_nonneg _).trans (hC j 0)
  refine ⟨∑ j, C j,fun n => ?_⟩
  let j : Fin p := ⟨n%p,Nat.mod_lt n hp⟩
  have hj : p*(n/p)+j.val = n := (Nat.div_add_mod n p)
  have he := hC j (n/p)
  dsimp only at he
  rw [hj] at he
  exact he.trans (Finset.single_le_sum (f := C) (fun k _ => hc k) (Finset.mem_univ j))

theorem residue_bound {p q : ℕ} {γ δ : ℝ} {h k a : J} {y : ℕ → J}
    (hp : 0 < p) (hγ : γ^p = δ^q) (hk : h^p = k^q)
    (hr : ∀ j : Fin p, ∃ u : ℕ → J, WeakBound (fun n => δ^n • (u n - k^n * (h^j.val * a))) ∧
      ∀ n, y (p*n+j.val) = u (q*n)) :
    WeakBound (fun n => γ^n • (y n-h^n*a)) := by
  apply weak_residue hp
  intro j
  obtain ⟨u,hu,hy⟩ := hr j
  have he (n : ℕ) : γ^(p*n+j.val) • (y (p*n+j.val)-h^(p*n+j.val)*a) =
      γ^j.val • (δ^(q*n) • (u (q*n)-k^(q*n)*(h^j.val*a))) := by
    rw [hy,smul_smul,pow_add γ,pow_mul γ,hγ,pow_add h,pow_mul h,hk,pow_mul δ,pow_mul k,
      mul_assoc,
      mul_comm (γ^j.val)]
  simp only [he]
  exact weak_scale _ (weak_comp hu (fun n => q*n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
