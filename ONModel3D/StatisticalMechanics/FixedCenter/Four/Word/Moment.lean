module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Tangent

/-! A direct exponential moment for the full family from the pressure of the original-site harmonic, oneaxis/branch.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}
open Five.Change (Moment)

variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq V] [DecidableEq E]
  {v B : ℝ}

theorem Family.moment (h : Family G ξ k m) (hs : 0 < s) (hs' : s ≤ 1)
    (hv : Scale G.β m v)
    (hm : Moment (G.snap s) (fun x => shift N G.β k m v *
      ∑ i, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i)) B) :
    Moment (G.snap s) (fun x => v * ∑ j, observe G s (ξ j) x)
      (B + v ^ 4 * Fintype.card J) := by
  let X (x : Snapshot N V E) := v * ∑ j, observe G s (ξ j) x
  let t := shift N G.β k m v
  let Y (x : Snapshot N V E) := t * ∑ i, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i)
  let W := tilt G s ξ (fun _ => v)
  let P (j : J) := inserted G s ξ (fun _ => v) (ξ j)
  let Q (i : V) (x : Snapshot N V E) :=
    Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) * W x
  have he (x) : Real.exp (X x) = W x := (tilt_uniform G ξ s v x).symm
  have hi (j : J) (_ : j ∈ Finset.univ) : Integrable (P j) (G.snap s) :=
    integrable_inserted G s ξ _ (ξ j)
  have hj (i : V) (_ : i ∈ Finset.univ) : Integrable (Q i) (G.snap s) :=
    integrable_endpoint G ξ _ s i k
  have hp (x) : X x * Real.exp (X x) = v * ∑ j, P j x := by
    rw [he, show X x = _ from rfl, mul_assoc, Finset.sum_mul]
    rfl
  have hq (x) : Y x * Real.exp (X x) = t * ∑ i, Q i x := by
    rw [he, show Y x = _ from rfl, mul_assoc, Finset.sum_mul]
  apply tangent_moment (X := X) (Y := Y) _ hm
  · simp only [hp]
    exact (integrable_finsetSum _ hi).const_mul _
  · simp only [hq]
    exact (integrable_finsetSum _ hj).const_mul _
  · simp only [hp, hq]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hi, integral_finsetSum _ hj]
    simp only [he]
    exact h.sum hs hs' hv
  · simp only [he]
    exact integrable_tilt G s ξ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
