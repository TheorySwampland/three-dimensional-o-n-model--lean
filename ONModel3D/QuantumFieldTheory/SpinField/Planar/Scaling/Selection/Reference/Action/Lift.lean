module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Remainder

/-! A sequence of ordinary test maps lifts by convolution to a formal linear operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [DecidableEq ι]

omit [Module ℝ G] in
private theorem exchange (d : ι →₀ ℕ) (f : (ι →₀ ℕ) → (ι →₀ ℕ) → (ι →₀ ℕ) → G) :
    (∑ p ∈ antidiagonal d, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2) =
    ∑ p ∈ antidiagonal d, ∑ q ∈ antidiagonal p.2, f q.1 p.1 q.2 := by
  rw [sum_sigma',sum_sigma']
  let e := fun x : Σ _ : (ι →₀ ℕ) × (ι →₀ ℕ), (ι →₀ ℕ) × (ι →₀ ℕ) =>
    (⟨(x.2.1,x.1.1+x.2.2),(x.1.1,x.2.2)⟩ :
      Σ _ : (ι →₀ ℕ) × (ι →₀ ℕ), (ι →₀ ℕ) × (ι →₀ ℕ))
  refine sum_nbij' e e ?_ ?_ ?_ ?_ ?_ <;>
    rintro ⟨⟨a,b⟩,⟨c,h⟩⟩ hm <;>
    simp only [mem_sigma,mem_antidiagonal,e] at hm ⊢ <;>
    obtain ⟨rfl,rfl⟩ := hm <;> simp [add_left_comm]

def lift (A : (ι →₀ ℕ) → E →ₗ[ℝ] F) : Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι F where
  toFun x := ofFn fun d => ∑ a ∈ antidiagonal d, A a.1 (term a.2 x)
  map_add' x y := by
    apply ext
    intro d
    simp only [term_ofFn,map_add,sum_add_distrib]
  map_smul' c x := by
    apply ext
    intro d
    simp only [term_ofFn,term_smul,RingHom.id_apply,map_sum,map_smul,Finset.smul_sum]
    exact exchange d (fun i j k => coeff j c • A i (term k x))

theorem lift_term (A : (ι →₀ ℕ) → E →ₗ[ℝ] F) (x : Series ι E) (d : ι →₀ ℕ) :
    term d (lift A x) = ∑ a ∈ antidiagonal d, A a.1 (term a.2 x) := rfl

theorem lift_initial (A : (ι →₀ ℕ) → E →ₗ[ℝ] F) (x : Series ι E) :
    term 0 (lift A x) = A 0 (term 0 x) := by simp [lift_term]

theorem lift_embed (A : (ι →₀ ℕ) → E →ₗ[ℝ] F) (x : E) (d : ι →₀ ℕ) :
    term d (lift A (embed x)) = A d x := by
  rw [lift_term,sum_eq_single_of_mem (d,0) (by simp),initial]
  intro a ha h
  have hn : a.2 ≠ 0 := fun h₀ => h (Prod.ext (by simpa [h₀] using mem_antidiagonal.mp ha) h₀)
  rw [term_embed,ite_eq_right hn,map_zero]

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
