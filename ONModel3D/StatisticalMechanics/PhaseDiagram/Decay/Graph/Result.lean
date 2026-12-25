module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.SignColour
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Exponential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.JointZero
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateArm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateRow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign

/-! The finite graph comparisons of section 2 of the survey `decay-vanish.md`, collected
for the modules which use them. The graph is finite and ferromagnetic with zero field,
the number of components is arbitrary, and all windows are nonnegative unless stated.
The same comparisons hold for every boundary state, in the namespace `Graph.State`.
The laws of several bridges and their times are in the namespace `Graph.Bridge.Result`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph

open Source (average inner outer)

/-- The comparisons of tables of planar charges on one finite graph. -/
structure Comparison {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} (u v : E → I) (J : E → ℝ)
    (i j : Fin N) : Prop where
  /-- The source of both signs, continuity/cone-source.md (3). -/
  source : ∀ {A B : Type} [Fintype A] [Fintype B] {f : A → I → ℝ} {g : B → I → ℝ} {x : A → ℂ}
    {y : B → ℂ}, (∀ a, 0 ≤ f a) → (∀ b, 0 ≤ g b) → (∀ a, 0 < (x a).re) → (∀ b, 0 < (y b).re) →
      average u v J (fun σ => Complex.exp (inner i j f x σ + outer i j g y σ)) ≠ 0
  /-- The same for the polynomials truncated in both signs. They have nonnegative
  coefficients (`Source.joint_expand`, `Source.weightOf_nonneg`) and tend to the source mean
  with all mixed derivatives (`Source.joint_locallyUniform`, `Source.tendsto_mixed`). -/
  truncated : ∀ {A B : Type} [Fintype A] [Fintype B] {f : A → I → ℝ} {g : B → I → ℝ} (n : ℕ)
    {w : A ⊕ B → ℂ}, (∀ a, 0 ≤ f a) → (∀ b, 0 ≤ g b) → (∀ c, 0 < (w c).re) →
      Source.joint u v J i j f g n w ≠ 0
  /-- The sign of the deficit for a base window of arbitrary signs, traceaxis/exchange.md (1). -/
  sign : ∀ (x : I → ℝ) {f g : I → ℝ}, 0 ≤ f → 0 ≤ g → 0 ≤ deficit u v J i j x f g
  /-- The deficit is positive semidefinite on all real windows. -/
  form : ∀ {p : I → ℝ}, 0 ≤ p → ∀ x : I → ℝ, 0 ≤ deficit u v J i j p x x
  /-- The Cauchy inequality of the deficit. -/
  cauchy : ∀ {p : I → ℝ}, 0 ≤ p → ∀ x y : I → ℝ,
    deficit u v J i j p x y ^ 2 ≤ deficit u v J i j p x x * deficit u v J i j p y y
  /-- One more label after a table of positive labels, replica/coefficient.md (1). -/
  row : ∀ {W f : I → ℝ} {P : Multiset (I → ℝ)}, 0 ≤ W → 0 ≤ f → (∀ g ∈ P, 0 ≤ g) →
    0 < mass u v J i j W P →
      mass u v J i j W (f ::ₘ P) / mass u v J i j W P ≤ two u v J i j f W ∧
        |mass u v J i j W (f ::ₘ P) / mass u v J i j W P - two u v J i j f W| ≤
          √(P.card * deficit u v J i j W f f)
  /-- The arm mass against the share of one end, replica/ward.md (2). -/
  arm : ∀ {p W q : I → ℝ} {k : ℕ}, 0 ≤ p → 0 ≤ W → 0 ≤ q → 1 ≤ k →
    0 < Graph.arm u v J i j p k W →
      Graph.arm u v J i j p k q / Graph.arm u v J i j p k W ≤ share u v J i j p k W q ^ k

/-- All comparisons hold for nonnegative couplings. -/
theorem comparison {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} (u v : E → I)
    {J : E → ℝ} (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) : Comparison u v J i j where
  source hf hg hx hy := Source.exponential_ne_zero hij hJ hf hg hx hy
  truncated n _ hf hg hw := Source.joint_ne_zero hij hJ hf hg n hw
  sign x _ _ hf hg := deficit_nonneg hij hJ x hf hg
  form hp x := deficit_self_nonneg hij hJ hp x
  cauchy hp x y := deficit_sq_le hij hJ hp x y
  row hW hf hP hm := Row.mass_error hij hJ hW hf hP hm
  arm hp hW hq hk hA := Source.arm_le hij hJ hp hW hq hk hA

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph
end
