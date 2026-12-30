module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Domination

/-! Transport a bounded local reading of the left record through the self experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Stage

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D B : ℝ} {i : Site}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

variable [MeasurableSingletonClass V] {W : Type}

include s hξ

theorem left_test (hD : 0 ≤ D) (t : Θ) (f : Ω → W)
    (hl : (∃ i ∈ box (3*R+2*L), Nearby (T t) f i (M*L^4)) ∨ Distant (T t) f)
    (g : W → ℝ) (hg : ∀ w, 0 ≤ g w) (hg' : ∀ w, g w ≤ 1) :
    payment ξ (fun y z => (T t y z).left (g ∘ f)) ≤ D * (J.Q.mean (g ∘ f) + E) := by
  have hb (x : Ω) : |(g ∘ f) x| ≤ 1 := by
    rw [Function.comp_apply,abs_of_nonneg (hg _)]
    exact hg' _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.self_test t _ hb) hD)
  apply s.local_test hξ _ (fun y => (T t y y).left (g ∘ f))
  · exact fun y => (T t y y).nonnegative fun x _ => hg (f x)
  rcases hl with ⟨i,hi,he⟩|he
  · exact Or.inl ⟨i,hi,fun y z hy v hv => he y z hy v hv g⟩
  exact Or.inr fun y z hy => he y z hy g

theorem left_cost (hD : 0 ≤ D) (f : Θ → Ω → W)
    (hl : ∀ t, (∃ i ∈ box (3*R+2*L), Nearby (T t) (f t) i (M*L^4)) ∨ Distant (T t) (f t))
    (g : W → ℝ) (hg : ∀ w, 0 ≤ g w) (hg' : ∀ w, g w ≤ 1)
    (hb : ∀ t, J.Q.mean (g ∘ f t) ≤ B) :
    cost J.θ T ξ (fun t x _ => g (f t x)) ≤ D * (B + E) := by
  rw [cost_swap]
  refine J.θ.mean_le fun t => ?_
  exact (s.left_test hξ hD t _ (hl t) g hg hg').trans
    (mul_le_mul_of_nonneg_left (add_le_add (hb t) le_rfl) hD)

theorem left_reading (hD : 0 ≤ D) (hi : i ∈ box (3*R+2*L))
    (g : ℝ → ℝ) (hg : ∀ r, 0 ≤ g r) (hg' : ∀ r, g r ≤ 1)
    (hb : ∀ t, J.Q.mean (g ∘ J.A t i) ≤ B) :
    cost J.θ T ξ (fun t x _ => g (J.A t i x)) ≤ D * (B + E) := by
  apply s.left_cost hξ hD (fun t => J.A t i) _ g hg hg' hb
  intro t
  rcases s.draw.localA t i hi with h|h
  · exact Or.inl ⟨i,hi,h⟩
  exact Or.inr h.1

theorem left_word [Fintype U] (hD : 0 ≤ D) (hi : i ∈ box (3*R'+2*L'))
    (g : Word U (M'*L'^4) → ℝ) (hg : ∀ r, 0 ≤ g r) (hg' : ∀ r, g r ≤ 1) :
    cost J.θ T ξ (fun _ x _ => g (slice i (M'*L'^4) (J.X x))) ≤
      D * ((∑ u, entries p (box (8*R')) u * g (slice i (M'*L'^4) u)) + E) :=
  s.left_cost hξ hD (fun _ => slice i (M'*L'^4) ∘ J.X)
    (fun t => s.draw.localX t i hi) g hg hg'
    (fun _ => (s.exact.fine_mean (fun u => g (slice i (M'*L'^4) u))).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Stage
end
