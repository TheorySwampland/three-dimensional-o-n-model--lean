module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Fiber

/-! Telescoping one coordinate difference of a common center across
any finite set of legs. The residual shifts are fixed lattice vectors
and disappear in the continuum limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open Fixed.Gap.Compact (analytic_derivatives derivatives_sum)

variable {m n : ℕ} {a : ℕ → Spacing} {x : Config 2 n}
    {H : Config 2 m → ℝ} {F : ℕ → (Fin m → Site) → ℝ}

def Samples (a : ℕ → Spacing) (I : List (Fin n × Fin 3)) (x : Config 2 n)
    (f : ℕ → (Fin n → Site) → ℝ) (g : Config 2 n → ℝ) : Prop :=
  ∀ u : ℕ → Fin n → Site, Tendsto (fun j => position (a j) ∘ u j) atTop (𝓝 x) →
    Tendsto (fun j => differences (a j) I (f j) (u j)) atTop (𝓝 (derivatives I g x))

theorem Samples.add {I : List (Fin n × Fin 3)} {f f' : ℕ → (Fin n → Site) → ℝ}
    {g g' : Config 2 n → ℝ} (h : Samples a I x f g) (h' : Samples a I x f' g')
    (hg : AnalyticAt ℝ g x) (hg' : AnalyticAt ℝ g' x) :
    Samples a I x (fun j v => f j v + f' j v) (fun y => g y + g' y) := by
  intro u hu
  simp only [differences_add, derivatives_add hg hg']
  exact (h u hu).add (h' u hu)

theorem Samples.zero (a : ℕ → Spacing) (I : List (Fin n × Fin 3)) (x : Config 2 n) :
    Samples a I x (fun _ _ => 0) (fun _ => 0) := by
  have hl (b : Spacing) : differences b I (fun _ => 0) = fun _ => 0 := by
    induction I with
    | nil => rfl
    | cons p I ih =>
      change (fun v => (differences b I (fun _ => 0) (v + single p) -
        differences b I (fun _ => 0) v) / b.val) = _
      simp only [ih, sub_zero, zero_div]
  have hr : derivatives I (fun _ => 0) = fun _ => 0 := by
    clear hl
    induction I with
    | nil => rfl
    | cons p I ih =>
      change (fun v => fderiv ℝ (derivatives I (fun _ => 0)) v (single p)) = _
      simp only [ih, fderiv_const_apply, zero_apply]
  intro u _
  simp only [hl,hr]
  exact tendsto_const_nhds

theorem differences_snoc (b : Spacing) (I : List (Fin m × Fin 3))
    (p : Fin m × Fin 3) (f : (Fin m → Site) → ℝ) :
    differences b (I ++ [p]) f =
      differences b I (fun u => (f (u + single p) - f u) / b.val) := by
  simp only [differences, List.foldr_append, List.foldr_cons, List.foldr_nil, single]

theorem derivatives_snoc (I : List (Fin m × Fin 3)) (p : Fin m × Fin 3) (H : Config 2 m → ℝ) :
    derivatives (I ++ [p]) H = derivatives I (fun y => fderiv ℝ H y (single p)) := by
  simp only [derivatives, List.foldr_append, List.foldr_cons, List.foldr_nil, single]

theorem Matched.step {y : Config 2 m} (h : Matched a F H y) (p : Fin m × Fin 3) :
    Matched a (fun j u => (F j (u + single p) - F j u) / (a j).val)
      (fun v => fderiv ℝ H v (single p)) y := by
  refine ⟨analytic_derivatives h.analytic [p], ?_⟩
  intro I u hu
  simpa only [differences_snoc, derivatives_snoc] using h.limit (I ++ [p]) u hu

def Pull (a : ℕ → Spacing) (x : Config 2 n) (s : Fin m → Fin n)
    (z : Config 2 m) (I : List (Fin n × Fin 3)) : Prop :=
  ∀ {F : ℕ → (Fin m → Site) → ℝ} {H : Config 2 m → ℝ} {o : ℕ → Fin m → Site},
    Matched a F H (x ∘ s + z) →
    Tendsto (fun j => position (a j) ∘ o j) atTop (𝓝 z) →
    Samples a I x (fun j v => F j (v ∘ s + o j)) (fun w => H (w ∘ s + z))

variable {s : Fin m → Fin n} {z : Config 2 m} {o : ℕ → Fin m → Site}
    {I : List (Fin n × Fin 3)}

theorem analytic_along (h : AnalyticAt ℝ H (x ∘ s + z)) (e : Config 2 m) :
    AnalyticAt ℝ (fun w : Config 2 n => fderiv ℝ H (w ∘ s + z) e) x :=
  (((ContinuousLinearMap.apply ℝ ℝ e).analyticAt _).comp h.fderiv).comp
    (f := fun w : Config 2 n => w ∘ s + z) (select_analytic s z x)

theorem telescope (ha : Vanishing a) (h : Matched a F H (x ∘ s + z))
    (ho : Tendsto (fun j => position (a j) ∘ o j) atTop (𝓝 z))
    (ih : Pull a x s z I) (S : Finset (Fin m)) (i : Fin 3) :
    Samples a I x (fun j v =>
      (F j (v ∘ s + o j + increment S i) - F j (v ∘ s + o j)) / (a j).val)
      (fun w => fderiv ℝ H (w ∘ s + z) (increment S i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [increment, Finset.sum_empty, add_zero, sub_self, zero_div, map_zero]
    exact Samples.zero _ _ _
  | @insert k S hk hs =>
    have h₁ := ih (h.step (k,i)) (position_offset ha ho (increment S i))
    have h₂ := h₁.add hs (analytic_along h.analytic _) (analytic_along h.analytic _)
    have he : increment (insert k S) i = increment S i + (single (k,i) : Fin m → Site) := by
      rw [increment, increment, Finset.sum_insert hk, add_comm]
    have he' : increment (insert k S) i = (single (k,i) : Config 2 m) + increment S i := by
      rw [increment, increment, Finset.sum_insert hk]
    simpa only [he, he', map_add, ← add_assoc, ← add_div, sub_add_sub_cancel] using h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
