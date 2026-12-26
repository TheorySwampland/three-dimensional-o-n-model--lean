module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Marginal

/-! One-time word pressures from an endpoint log moment of the original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}
open Five.Change (Moment)
variable [Fintype V] [Fintype E] [Fintype J] {v B : ℝ}

theorem signed (G : Graph N V E) (ξ : J → XY.Charge (Table V E)) (hs : 0 < s)
    (hm : Moment (G.snap s) (fun x => |v| * ∑ j, observe G s (ξ j) x) B) :
    Moment (G.snap s) (fun x => v * ∑ j, observe G s (ξ j) x) B := by
  let f (u : ℝ) (y : Table V E → Circle) := u * ∑ j, XY.re (ξ j y)
  have hf (u : ℝ) : Continuous (f u) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ =>
      XY.continuous_re.comp (map_continuous (ξ j)))
  refine (View.projects G hs).compare (F := fun _ => f v) (G := fun _ => f |v|)
    ((hf _).measurable.comp measurable_snd) ((hf _).measurable.comp measurable_snd)
    (fun _ => hf _) (fun _ => hf _) ?_ hm
  intro ω hA
  have he (u : ℝ) (y : Table V E → Circle) :
      Real.exp (f u y) = XY.angleWeight ξ (fun _ => u) 1 y := by
    simp only [XY.angleWeight, f, Pi.one_apply, mul_one, Finset.mul_sum]
  simp only [he]
  exact signed_moment_le (graph G) ξ hA (fun _ => v)

variable [DecidableEq V] [DecidableEq E]

theorem Family.mean (h : Family G ξ k m) (hs : 0 < s) (hs' : s ≤ 1)
    (hv : Scale G.β m v)
    (hm : Real.log (LeeYang.mean G.H (fun σ => Real.exp (shift N G.β k m v *
      ∑ i, Harmonic.endpoint G.a G.b G.c G.d k (σ i)))) ≤ B) :
    Moment (G.snap s) (fun x => v * ∑ j, observe G s (ξ j) x)
      (B + v ^ 4 * (m + 1 : ℝ) * Fintype.card V) := by
  refine (h.moment hs hs' hv (endpoint_moment G s _ hm)).mono ?_
  rw [mul_assoc (v ^ 4)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h.card (by positivity)) _

theorem Family.signed_mean (h : Family G ξ k m) (hs : 0 < s) (hs' : s ≤ 1)
    (hv : Scale G.β m |v|)
    (hm : Real.log (LeeYang.mean G.H (fun σ => Real.exp (shift N G.β k m |v| *
      ∑ i, Harmonic.endpoint G.a G.b G.c G.d k (σ i)))) ≤ B) :
    Moment (G.snap s) (fun x => v * ∑ j, observe G s (ξ j) x)
      (B + v ^ 4 * (m + 1 : ℝ) * Fintype.card V) := by
  refine signed G ξ hs ?_
  simpa only [show |v| ^ 4 = v ^ 4 from Even.pow_abs (by decide : Even 4) v] using
    h.mean hs hs' hv hm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
