module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Operations on curvature charts. A correction to the profile that is
controlled with the same rate and vanishes at every fixed curvature can
be added. The rate, the neighbourhood and the depth can be made worse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Peak.Curvature Filter Real Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O U : Set X} {m : X → ℝ}
    {C D x y : ℝ} {f g : ℝ → ℝ}

theorem controlled_add (hf : Controlled C x f) (hg : Controlled D x g) :
    Controlled (C+D) x (fun s => f s + g s) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,b+d,h.measurable.add k.measurable,h.deep,(abs_add_le _ _).trans
    (add_le_add h.constant k.constant),(abs_add_le _ _).trans (add_le_add h.linear k.linear),
    fun s hs => ?_,fun s hs => ?_⟩
  · rw [show f s + g s - (a+c+(b+d)*s) = (f s-(a+b*s))+(g s-(c+d*s)) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.small s hs) (k.small s hs))
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.large s hs) (k.large s hs))

theorem controlled_shrink (hf : Controlled C x f) (h : y ≤ x) (hy : 2 ≤ exp y) : Controlled C y f := by
  obtain ⟨a,b,hf⟩ := hf
  have h₁ := exp_le_exp.mpr h
  have h₂ := exp_le_exp.mpr (neg_le_neg h)
  exact ⟨a,b,hf.measurable,hy,hf.constant,hf.linear,fun s hs => hf.small s ⟨h₂.trans hs.1,hs.2⟩,
    fun s hs => hf.large s ⟨hs.1,hs.2.trans h₁⟩⟩

/-- A correction of the profile of a chart, with no contribution at a fixed curvature. -/
structure Extra (A : Chart Y F O m) where
  C : ℝ
  term : ℝ → ℝ → ℕ → ℝ → ℝ
  estimate : ∀ L R : ℝ, A.T ≤ L → (∀ s ∈ Icc L R, Y s ∈ O) →
    ∀ j : ℕ, A.D ≤ (j:ℝ)-L → A.D ≤ R-j → Controlled C (A.γ*scale A.β L R j) (term L R j)
  vanish : ∀ (t : ℕ → ℕ) (L R : ℕ → ℝ) (P : X), P ∈ F →
    Tendsto L atTop atTop → (∀ᶠ i in atTop, ∀ s ∈ Icc (L i) (R i), Y s ∈ O) →
    Tendsto (fun i => (t i : ℝ)-L i) atTop atTop → Tendsto (fun i => R i-(t i : ℝ)) atTop atTop →
    Tendsto (fun i => Y (t i)) atTop (𝓝 P) →
    ∀ s > 0, Tendsto (fun i => term (L i) (R i) (t i) s) atTop (𝓝 0)

/-- The corrected chart has the same window and the same limit. -/
def _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Chart.add (A : Chart Y F O m)
    (E : Extra A) : Chart Y F O m where
  β := A.β
  γ := A.γ
  T := A.T
  D := A.D
  C := A.C+E.C
  profile L R j s := A.profile L R j s + E.term L R j s
  sphere := A.sphere
  power := A.power
  rate := A.rate
  estimate L R hL hO j h₁ h₂ := controlled_add (A.estimate L R hL hO j h₁ h₂) (E.estimate L R hL hO j h₁ h₂)
  pointwise t L R P hP hL hO h₁ h₂ hY s hs := by
    simpa only [add_zero] using (A.pointwise t L R P hP hL hO h₁ h₂ hY s hs).add
      (E.vanish t L R P hP hL hO h₁ h₂ hY s hs)
  finite := A.finite

/-- A smaller rate, a smaller neighbourhood and a later start. -/
def _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Chart.restrict (A : Chart Y F O m)
    (hU : U ⊆ O) {γ T D : ℝ} (hγ : 0 < γ) (hle : γ ≤ A.γ) (hT : A.T ≤ T) (hD : A.D ≤ D)
    (hdeep : ∀ L R : ℝ, ∀ j : ℕ, T ≤ L → D ≤ (j:ℝ)-L → D ≤ R-j → 2 ≤ exp (γ*scale A.β L R j) ∧
      0 ≤ scale A.β L R j) : Chart Y F U m where
  β := A.β
  γ := γ
  T := T
  D := D
  C := A.C
  profile := A.profile
  sphere := A.sphere
  power := A.power
  rate := hγ
  estimate L R hL hO j h₁ h₂ := by
    obtain ⟨h₃,h₄⟩ := hdeep L R j hL h₁ h₂
    exact controlled_shrink (A.estimate L R (hT.trans hL) (fun s hs => hU (hO s hs)) j
      (hD.trans h₁) (hD.trans h₂)) (mul_le_mul_of_nonneg_right hle h₄) h₃
  pointwise t L R P hP hL hO := A.pointwise t L R P hP hL (hO.mono fun _ h s hs => hU (h s hs))
  finite := A.finite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
