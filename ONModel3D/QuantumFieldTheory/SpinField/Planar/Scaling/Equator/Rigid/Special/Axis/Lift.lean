module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Trial

/-! A spectral trial lifted to a physical diamond. The lower-edge
norms are exact, and the upper edge uses a contraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open MeasureTheory Filter Complex Set Spectral
open Poisson (transform)
open Tip (shift bend logRate)
open scoped ContDiff Topology ComplexConjugate InnerProductSpace Real

variable {σ : Measure ℝ} {q b C ε : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Y : ℝ → (ℝ → ℝ) → E} {A : ℝ → ℝ → ClosedSubmodule ℝ E}

open UniqueCFT.Modular.Inclusion (top_point)

theorem lift_trial (hq : 0 < q) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (heven : ∀ x, g (-x) = g x)
    (h : σ ≤ ENNReal.ofReal C • Spectral.weight q) (he : 0 < ε)
    (hY : ∀ a, ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ⟪Y a f,Y a g⟫_ℂ = ∫ x, conj (transform f x) * transform g x ∂σ)
    (hA : ∀ a d : ℝ, 0 < a → 0 < d → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ Ioo (-a) d → Y a f ∈ A a d) :
    ∃ R > (0:ℝ), ∃ τ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ a d : ℝ, R < a → R < d →
      ∃ (X : ℂ → E) (V : E), X 0 = Y a g ∧ Half.Bounded X ∧
        (∀ t : ℝ, X t ∈ A a d) ∧ HasDerivAt (fun t : ℝ => X t) V 0 ∧
        Tip.join a d * energy q h g - ε ≤ (⟪X 0,V⟫_ℂ).im ∧
        (∀ t : ℝ, ‖X t‖ ^ 2 = cost q h g (bend a d t) (logRate a d t)) ∧
        (∀ t : ℝ, ‖X (t + π*I)‖ ^ 2 ≤ K) ∧
        ∀ t : ℝ,
          let u := -Real.exp t
          a*u+d ≠ 0 → |Tip.skew a d u| < τ →
          ‖X (t + π*I)‖ ^ 2 ≤ cost q h g (Tip.skew a d u) (Tip.zoom a d u) := by
  obtain ⟨R,hR,τ,hτ,K,hK,htrial⟩ := Spectral.trial hq hg hc heven h he
  obtain ⟨L,_,hl⟩ := Packet.inside hq hg hc h
  refine ⟨max R L,hR.trans_le (le_max_left ..),τ,hτ,K,hK,fun a d ha hd => ?_⟩
  obtain ⟨ha',ha₀⟩ := max_lt_iff.mp ha
  obtain ⟨hd',hd₀⟩ := max_lt_iff.mp hd
  obtain ⟨X,V,hx,hv,hlo,hb,hk,hf,hu⟩ := htrial a d ha' hd'
  obtain ⟨U,hU,hw,hm⟩ := Packet.extend (hY a)
  have hx₀ : ⇑(X 0) =ᵐ[σ] transform g := by rw [hx]; exact Packet.initial hq hg hc h
  have hy (t : ℝ) : ∃ f, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ioo (-a) d ∧ ⇑(X t) =ᵐ[σ] transform f := by
    rw [hf]
    exact hl a d ha₀ hd₀ t
  have hi (t : ℝ) : ⟪U (X 0),U (X t)⟫_ℂ = ⟪X 0,X t⟫_ℂ := by
    obtain ⟨f,hs,hc',_,hh⟩ := hy t
    exact hm _ _ _ _ hg hc hs hc' hx₀ hh
  obtain ⟨hder,hinner⟩ := Packet.pairing (U := U) hv hi
  have hcU (z : ℂ) : ‖U (X z)‖ ^ 2 ≤ ‖X z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((U.le_of_opNorm_le hU _).trans_eq (one_mul _)) 2
  refine ⟨fun z => U (X z),U V,hw _ _ hg hc hx₀,Packet.map_bounded U hb,?_,hder,
    hlo.trans_eq (congrArg im hinner.symm),?_,fun t => (hcU _).trans (hk _ (top_point t)),
    fun t hn hr => (hcU _).trans_eq (hu t hn hr)⟩
  · intro t
    obtain ⟨f,hs,hc',hsub,hh⟩ := hy t
    change U (X t) ∈ A a d
    rw [hw _ _ hs hc' hh]
    exact hA a d (hR.trans ha') (hR.trans hd') f hs hc' hsub
  intro t
  obtain ⟨f,hs,hc',_,hh⟩ := hy t
  have hi' := hm f f (X t) (X t) hs hc' hs hc' hh hh
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hi'
  have ht : ‖U (X t)‖ ^ 2 = ‖X t‖ ^ 2 :=
    Complex.ofReal_injective (by rw [ofReal_pow,ofReal_pow]; exact hi')
  change ‖U (X t)‖ ^ 2 = _
  rw [ht,hf,trajectory_norm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
