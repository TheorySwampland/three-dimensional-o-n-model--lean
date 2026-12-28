module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Lattice

/-! The lattice remainder estimate passes to any separated limit
of the rescaled critical spins. This step uses no rate of convergence
in the mesh, including near the collision locus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation Reflect
open scoped Topology

variable {ν : State} {n : ℕ} {K : Kernel 2} {x : Config 2 n} {a b : Point 2}
    {A : ℕ → Kernel 2} {d : ℕ → ℝ} {u : ℕ → ℕ} {Δ : ℝ}

def Bounded (K : Kernel 2) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) {x : Config 2 n} {a b : Point 2} {C : ℝ}, 0 < C →
    Function.Injective x → a ≠ b → (∀ i, a ≠ x i) → (∀ i, b ≠ x i) →
    (∀ i, pair K a (x i) < C) → (∀ i, pair K b (x i) < C) →
    (∀ i j, i ≠ j → pair K (x i) (x j) < C) →
    |channel K (extend s) (prepend a b x) - pair K a b * channel K s x| ≤
      cost C (plus s).length (minus s).length

theorem distinct (hi : Function.Injective x) (hne : a ≠ b) (ha : ∀ i, a ≠ x i)
    (hb : ∀ i, b ≠ x i) : Function.Injective (prepend a b x) := by
  refine Fin.cons_injective_of_injective ?_ (Fin.cons_injective_of_injective ?_ hi)
  · rintro ⟨i, he⟩
    cases i using Fin.cases
    · exact hne he.symm
    case succ i => exact ha i he.symm
  rintro ⟨i, he⟩
  exact hb i he.symm

theorem tendsto_pair (ha : Along A d u K Δ) (hne : a ≠ b) :
    Tendsto (fun i => pair (A (u i)) a b) atTop (𝓝 (pair K a b)) :=
  (ha.2 2 ![0,0] ![a,b] (Matrix.injective_pair_iff_ne.mpr hne)).const_mul 2

theorem bounded (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ j, ∃ (t : ℝ) (f : Point 2 → Site), 0 ≤ t ∧ A j = scaled ν t f)
    (ha : Along A d u K Δ) : Bounded K := by
  intro n s x a b C hc hi hn hx hy ha' hb' hd
  have h := (ha.charge (extend s) (distinct hi hn hx hy)).sub
    ((tendsto_pair ha hn).mul (ha.charge s hi))
  refine le_of_tendsto h.abs ?_
  have h₁ : ∀ᶠ j in atTop, ∀ i, pair (A (u j)) a (x i) ≤ C :=
    eventually_all.mpr fun i => (tendsto_pair ha (hx i)).eventually_le_const (ha' i)
  have h₂ : ∀ᶠ j in atTop, ∀ i, pair (A (u j)) b (x i) ≤ C :=
    eventually_all.mpr fun i => (tendsto_pair ha (hy i)).eventually_le_const (hb' i)
  have h₃ : ∀ᶠ j in atTop, ∀ i k, i ≠ k → pair (A (u j)) (x i) (x k) ≤ C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases he : i = k
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact ((tendsto_pair ha (hi.ne he)).eventually_le_const (hd i k he)).mono fun _ h _ => h
  filter_upwards [h₁, h₂, h₃] with j hj hk hl
  obtain ⟨t, f, ht, he⟩ := hw (u j)
  simp only [he] at hj hk hl ⊢
  exact lattice hν ht hc.le s hj hk hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
end
