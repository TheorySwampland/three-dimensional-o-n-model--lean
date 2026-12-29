module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Graph

/-! Apply the center recursion to the ordinary posterior coefficients.
Only the zero-order prediction and dependence on the input through
the current total degree are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Finset Reference.Action Reference.Action.Series

variable {ι : Type} [DecidableEq ι] {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V]
    {P G : Module.End ℝ E} {U : ι → E} {J : ι → E →ₗ[ℝ] ℝ}
    {A : Series ι E → (ι →₀ ℕ) → Module.End ℝ E}
    {x y : Series ι E}

structure Prediction (P : Module.End ℝ E)
    (A : Series ι E → (ι →₀ ℕ) → Module.End ℝ E) : Prop where
  initial : ∀ x, term 0 x = 0 → A x 0 = P
  causal : ∀ x y, term 0 x = 0 → term 0 y = 0 →
    ∀ d : ι →₀ ℕ, Same (d.degree+1) x y → A x d = A y d

def remainder (P : Module.End ℝ E) (A : Series ι E → (ι →₀ ℕ) → Module.End ℝ E)
    (x : Series ι E) := lift (A x) x - linear P x

theorem Prediction.term_remainder (h : Prediction P A) (hx : term 0 x = 0) (d : ι →₀ ℕ) :
    term d (remainder P A x) =
      ∑ a ∈ (antidiagonal d).erase (0,d), A x a.1 (term a.2 x) := by
  rw [remainder,map_sub,lift_term,term_linear,sum_erase_eq_sub
    (show (0,d) ∈ antidiagonal d by simp),h.initial x hx]

theorem Prediction.gain (h : Prediction P A) (hx : term 0 x = 0) (hy : term 0 y = 0)
    {n : ℕ} (hxy : Same n x y) :
    Same (n+1) (remainder P A x) (remainder P A y) := by
  intro d hd
  rw [h.term_remainder hx,h.term_remainder hy]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  obtain ⟨hne,he⟩ := mem_erase.mp hab
  have hm : a+b=d := mem_antidiagonal.mp he
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_add] at hm
    exact hne (Prod.ext rfl hm)
  by_cases hb : b = 0
  · change A x a (term b x) = A y a (term b y)
    rw [hb,hx,hy,map_zero,map_zero]
  have hd' := congrArg Finsupp.degree hm
  rw [map_add] at hd'
  have ha' := mt (Finsupp.degree_eq_zero_iff a).mp ha
  have hb' := mt (Finsupp.degree_eq_zero_iff b).mp hb
  change A x a (term b x) = A y a (term b y)
  rw [hxy b (by omega),h.causal x y hx hy a (fun e he => hxy e (by omega))]

theorem Prediction.nonlinear (h : Prediction P A) : Nonlinear (remainder P A) := by
  refine ⟨fun x hx => ?_,fun _ _ h₁ h₂ _ hxy => h.gain h₁ h₂ hxy⟩
  have ht : Same 1 x 0 := by
    intro d hd
    rw [(Finsupp.degree_eq_zero_iff _).mp (Nat.lt_one_iff.mp hd),hx,map_zero]
  have he := h.gain hx (map_zero _) ht
  have hz : remainder P A 0 = 0 := by simp [remainder]
  rwa [hz] at he

variable [Fintype ι]

theorem Prediction.graph (h : Prediction P A) (hp : Splits P U J G) :
    ∃ W F, Graph U J (fun x => lift (A x) x) W F := by
  have he : (fun x => linear P x + remainder P A x) = fun x => lift (A x) x :=
    funext fun x => by rw [remainder,add_comm,sub_add_cancel]
  rw [← he]
  exact Center.graph hp h.nonlinear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
