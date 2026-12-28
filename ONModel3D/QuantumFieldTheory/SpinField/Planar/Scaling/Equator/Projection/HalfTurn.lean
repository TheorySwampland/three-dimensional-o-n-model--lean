module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Top

/-!
# Inversion from the ordered two-point law and one strip value

The geometric input is tested only on the intrinsic one-leg space.
The same top kernel applies on the two sides of the light cone and in
both time orders. The field is only tested against compact real windows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Reconstruction QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra Complex Inversion
open UniqueCFT.Diamond (minkowski)
open scoped Real InnerProductSpace ComplexConjugate

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {Δ c : ℝ} {θ : Conjugation E}

def Reverses (J : JointField 2 E (Fin 2)) (θ : Conjugation E) : Prop :=
  ∀ f g : RealTest, HasCompactSupport ⇑f → (∀ x, g x = f (timeMirror x)) →
    θ.act (leg J 0 f) = leg J 0 g

namespace Sector

variable {S : Sector J region H}

/-- The top test is entirely expressed in two real windows and the
explicit scalar kernel. -/
def HalfTurn (S : Sector J region H) (Δ c : ℝ) : Prop :=
  ∀ f, Inside region f → (∀ y ∈ tsupport ⇑f, minkowski y y ≠ 0) →
    ∃ F : ℂ → H, Bisognano.Crossing S.space F ∧ F 0 = S.vector f ∧
      ∀ g, Inside region g → ⟪S.vector g, F (π * I)⟫_ℂ = topPair Δ c g f

omit [CompleteSpace H] in
private theorem HalfTurn.branch (hs : S.HalfTurn Δ c) (ht : TwoPoint J Δ c)
    {f : RealTest} (hf : Inside region f) (h : ∀ y ∈ tsupport ⇑f, minkowski y y ≠ 0)
    (hsign : ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑f, 0 < minkowski x x * minkowski y y)
    {ρ : ℂ} (hn : ‖ρ‖ = 1)
    (hp : ∀ x ∈ region, ∀ y ∈ tsupport ⇑f, ρ * orderPhase Δ x (point false y) = 1) :
    S.Boundary f (ρ • leg J 0 (window false Δ hf h)) := by
  obtain ⟨F, hc, he, hu⟩ := hs f hf h
  refine ⟨?_, F, hc, he, fun g hg => (ht.top_pair hf h hp hg).trans (hu g hg).symm⟩
  rw [norm_smul, hn, one_mul, ht.quadratic.norm false hf h hsign]

theorem HalfTurn.inverts (hs : S.HalfTurn Δ c) (ht : TwoPoint J Δ c) (hr : Reverses J θ) :
    S.Inverts future Δ θ := by
  apply S.inverts_of_boundary ht.quadratic.controls
  · intro f hf h
    have hb := hs.branch ht hf (fun x hx => (h x hx).ne)
      (fun x hx y hy => mul_pos_of_neg_of_neg (h x hx) (h y hy)) (norm_one (α := ℂ))
      (fun _ hx _ hy => space_phase Δ hx (hf.2 hy) (h _ hy))
    rwa [one_smul] at hb
  · intro f hf h
    exact hs.branch ht hf (fun x hx => (h x hx).1.ne')
      (fun x hx y hy => mul_pos (h x hx).1 (h y hy).1) (phase_norm Δ)
      (fun _ hx _ hy => future_phase Δ hx (hf.2 hy) (h _ hy).1 (h _ hy).2)
  · intro f hf h
    have hn : ‖conj (phaseFactor Δ)‖ = 1 := by rw [Complex.norm_conj, phase_norm]
    have hm (x) (hx : x ∈ tsupport ⇑f) := (h x hx).1.ne'
    rw [map_smulₛₗ, hr _ _ (compact true Δ hf hm) (window_mirror hf hm)]
    exact hs.branch ht hf hm
      (fun x hx y hy => mul_pos (h x hx).1 (h y hy).1) hn
      (fun _ hx _ hy => past_phase Δ hx (hf.2 hy) (h _ hy).1 (h _ hy).2)

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
