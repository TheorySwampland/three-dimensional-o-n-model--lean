module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Mirror

/-! One window on one side of a plane, three windows on the other side,
summable/double.md (3). The six point input is the bound of summable/average.md
section 六阶 with the exact two-point subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (scalar_nonneg scalar_sq_le)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f g h l : Site →₀ ℝ} {n : Normal} {m : ℤ}

/-- Three fields after the subtraction of the contraction of the last two. -/
def triad (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (g h k : Site →₀ ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  field i g σ * field j h σ * field j k σ - green i ν h k * field i g σ

/-- The deficit controls the connected part of six fields. -/
def SixBound (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C : ℝ) : Prop :=
  ∀ F g h k g' h' k' : Site →₀ ℝ, 0 ≤ F → (∀ x, |g x| ≤ F x) → (∀ x, |h x| ≤ F x) →
    (∀ x, |k x| ≤ F x) → (∀ x, |g' x| ≤ F x) → (∀ x, |h' x| ≤ F x) → (∀ x, |k' x| ≤ F x) →
    |(∫ σ, triad i j ν g h k σ * triad i j ν g' h' k' σ ∂ν.toMeasure) -
      green i ν g g' * (green i ν h h' * green i ν k k' + green i ν h k' * green i ν k h')| ≤
      C * green i ν F F * form i j ν F F F F

theorem continuous_triad (g h k : Site →₀ ℝ) : Continuous (triad i j ν g h k) :=
  (((continuous_field i g).mul (continuous_field j h)).mul (continuous_field j k)).sub
    (continuous_const.mul (continuous_field i g))

theorem triad_reflect (g h k : Site →₀ ℝ)
    (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal) (m : ℤ)
    (σ : SpinConfiguration N) : triad i j ν g h k (σ ∘ n.mirror m) =
      triad i j ν (reflect n m g) (reflect n m h) (reflect n m k) σ := by
  have hg : green i ν (reflect n m h) (reflect n m k) = green i ν h k := by
    have hp := n.mirror_preserving hr m
    have hF := (continuous_field i h).mul (continuous_field i k)
    have hi := integral_map (f := fun σ => field i h σ * field i k σ) hp.aemeasurable
      hF.aestronglyMeasurable
    rw [hp.map_eq] at hi
    simp only [green,← field_reflect]
    exact hi.symm
  simp only [triad,field_reflect,hg]

/-- The connected four point function through the two sides of a plane. -/
theorem cross_sq_le (hr : IsReflectionPositiveState ν.toMeasure) {C : ℝ}
    (hC : SixBound i j ν C) {W : Site →₀ ℝ}
    (hs : (Above n m f ∧ Below n m g ∧ Below n m h ∧ Below n m l) ∨
      (Below n m f ∧ Above n m g ∧ Above n m h ∧ Above n m l))
    (hW : 0 ≤ W) (lg : ∀ x, |g x| ≤ W x) (lh : ∀ x, |h x| ≤ W x) (ll : ∀ x, |l x| ≤ W x)
    (lg' : ∀ x, |reflect n m g x| ≤ W x) (lh' : ∀ x, |reflect n m h x| ≤ W x)
    (ll' : ∀ x, |reflect n m l x| ≤ W x) :
    cross i j ν f g h l ^ 2 ≤ green i ν f (reflect n m f) *
      (2 * (green i ν g (reflect n m g) * green i ν h (reflect n m h) *
        green i ν l (reflect n m l)) + C * green i ν W W * form i j ν W W W W) := by
  let A : Set Site := g.support ∪ h.support ∪ l.support
  have hA : A.Finite := ((g.support.finite_toSet.union h.support.finite_toSet).union
    l.support.finite_toSet)
  have hG : IsLocalL2 ν.toMeasure A (triad i j ν g h l) := by
    refine ⟨(continuous_triad g h l).measurable,
      (continuous_triad g h l).memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ e => ?_⟩
    have e1 : field i g σ = field i g τ := field_congr (fun x hx => Or.inl (Or.inl hx)) e
    have e2 : field j h σ = field j h τ := field_congr (fun x hx => Or.inl (Or.inr hx)) e
    have e3 : field j l σ = field j l τ := field_congr (fun x hx => Or.inr hx) e
    simp only [triad,e1,e2,e3]
  have hF : IsLocalL2 ν.toMeasure (f.support : Set Site) (field i f) :=
    local_field i fun x hx => hx
  have hi : (∫ σ, field i f σ * triad i j ν g h l σ ∂ν.toMeasure) = -cross i j ν f g h l := by
    have e (σ : SpinConfiguration N) : field i f σ * triad i j ν g h l σ =
        field i f σ * field i g σ * (field j h σ * field j l σ) -
          green i ν h l * (field i f σ * field i g σ) := by simp only [triad]; ring
    have h1 : Integrable (fun σ => field i f σ * field i g σ * (field j h σ * field j l σ))
        ν.toMeasure := integrable (((continuous_field i f).mul (continuous_field i g)).mul
      ((continuous_field j h).mul (continuous_field j l)))
    have h2 : Integrable (fun σ => green i ν h l * (field i f σ * field i g σ)) ν.toMeasure :=
      integrable (continuous_const.mul ((continuous_field i f).mul (continuous_field i g)))
    simp only [e]
    rw [integral_sub h1 h2,integral_const_mul,cross,green]
    simp only [green]
    ring
  have hsq : (∫ σ, field i f σ * triad i j ν g h l σ ∂ν.toMeasure)^2 ≤
      (∫ σ, field i f σ * field i f (σ ∘ n.mirror m) ∂ν.toMeasure) *
        ∫ σ, triad i j ν g h l σ * triad i j ν g h l (σ ∘ n.mirror m) ∂ν.toMeasure := by
    rcases hs with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · have := scalar_sq_le hr n (le_refl m) hA
        (fun x hx => by rcases hx with (hx | hx) | hx; exacts [h2 x hx,h3 x hx,h4 x hx])
        f.support.finite_toSet h1 hG hF
      simpa only [mul_comm] using this
    · exact scalar_sq_le hr n (le_refl m) f.support.finite_toSet h1 hA
        (fun x hx => by rcases hx with (hx | hx) | hx; exacts [h2 x hx,h3 x hx,h4 x hx]) hF hG
  rw [hi,neg_sq] at hsq
  simp only [field_reflect,triad_reflect g h l hr] at hsq
  have p1 : 0 ≤ green i ν f (reflect n m f) := green_reflect_nonneg hr (by
    rcases hs with ⟨h1,_⟩ | ⟨h1,_⟩
    · exact .inr h1
    · exact .inl h1)
  have p2 : 0 ≤ green i ν g (reflect n m g) := green_reflect_nonneg hr (by
    rcases hs with ⟨_,h1,_⟩ | ⟨_,h1,_⟩
    · exact .inl h1
    · exact .inr h1)
  have p3 := green_reflect_sq (i := i) (f := h) (g := l) hr (n := n) (m := m) (by
    rcases hs with ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩
    · exact .inl ⟨h1,h2⟩
    · exact .inr ⟨h1,h2⟩)
  have p4 := green_reflect_sq (i := i) (f := l) (g := h) hr (n := n) (m := m) (by
    rcases hs with ⟨_,_,h1,h2⟩ | ⟨_,_,h1,h2⟩
    · exact .inl ⟨h2,h1⟩
    · exact .inr ⟨h2,h1⟩)
  have h6 := hC W g h l _ _ _ hW lg lh ll lg' lh' ll'
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ p1)
  have hc : green i ν h (reflect n m l) * green i ν l (reflect n m h) ≤
      green i ν h (reflect n m h) * green i ν l (reflect n m l) := by
    nlinarith [sq_nonneg (green i ν h (reflect n m l) - green i ν l (reflect n m h))]
  have := mul_le_mul_of_nonneg_left hc p2
  have := (abs_le.mp h6).2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
