module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Emit

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter Letter.Period Letter.Packet.Field Module MvPowerSeries Measured
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

/-- Start at a cylinder, then successively insert the given directions.
Keeping all words avoids any regularity requirement on observations
outside this family. -/
def follow (D : Row v r → Fin r → Row v r) (x : Letter.Pattern A × List (Fin r)) : Row v r :=
  x.2.foldl D (event v r x.1)

def observe (D : Row v r → Fin r → Row v r) :
    Terminal.Observation (Fin r) (Letter.Pattern A × List (Fin r)) where
  seed x := ((constantCoeff (reading s a (follow D x)) : ℝ) : ℂ)
  shift x i := (x.1,x.2 ++ [i])
  row _ := (⟨∅,fun _ => Classical.arbitrary A⟩,[])

variable (D : Row v r → Fin r → Row v r)

theorem follow_shift (x : Letter.Pattern A × List (Fin r)) (i : Fin r) :
    follow D ((observe s a D).shift x i) = D (follow D x) i := by
  simp only [observe,follow,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- The measured equations hold for every insertion word whenever
the derivative acts on the full formal test. -/
theorem quotients
    (h : ∀ M n, n ≤ M → ∀ (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) x,
      euler n (ψ (read a.drift M (reading s a x))).val =
        ∑ i, (euler n ∘ position ψ) i * (ψ (read a.drift M (reading s a (D x i)))).val) :
    Equation.OnQuotients (observe s a D) a.drift (reading s a ∘ follow D) := by
  refine Equation.of_euler (fun _ => rfl) ?_
  intro M n hn ψ x
  simp only [Function.comp_apply,follow_shift]
  exact h M n hn ψ _

open Filter Chain.Scale
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Chain.Scale.Nearby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Type}
    {O : Terminal.Observation (Fin r) β}

/-- Only the reachable states are charged. The alphabet weights
are chosen after the moment budgets and before the moving visit. -/
theorem lift (B : Meet.Reading.Tests A E) (Λ : Meet.Reading.Exhaustion)
    (w : ℕ → ℕ → ℝ)
    {W : ℝ → Letter.Pattern A → List (Fin r) → ℝ} {C : ℝ} (hC : 0 < C)
    (hD : ∀ u t, 0 ≤ u → u < t → t ≤ 1 → ∀ x l i,
      W t x (l ++ [i]) ≤ C/(t-u) * W u x l)
    (hW : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x l,
      ‖(constantCoeff (reading s a (follow D (x,l))) : ℝ)‖ ≤ W t x l)
    (hq : Equation.OnQuotients (observe s a D) a.drift (reading s a ∘ follow D))
    (hO : Period.Discrete a.drift O) (hg : Branch.Growth O) :
    ∃ c : Letter.Pattern A → ℝ,
      (∀ x, 0 < c x) ∧ (∀ x, c x ≤ 1) ∧ (∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) ∧
      Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0) ∧
      (∀ k, ∃ J ≥ (0:ℝ), ∀ x,
        c x * (∑ n ∈ Finset.range (Cost.depth Λ x), |w k n| ^ k) ≤ J) ∧
      ∃ Z : (Fin r → ℝ) → Nearby.TableSpace A, AnalyticAt ℝ Z 0 ∧
        ∀ x, complexSeries (Fin r) (MvPowerSeries.C (c x) * subst a.inverse
          (Center.Test.words v.estimates s.dynamics.Q x)) - scalar (fun u => Z u x) ∈
          forceIdeal (fun i => complexSeries (Fin r) (a.drift i)) := by
  refine emit (T := observe s a D) (F := a.drift) (p := reading s a ∘ follow D)
    B Λ w (fun z => (z,[])) (W := fun t x => W t x.1 x.2) hC
    (fun _ _ hu htu ht x i => hD _ _ hu htu ht x.1 x.2 i) ?_
    hq hO hg a.experiment.zero a.experiment.flat
  intro t ht hu x
  simpa only [observe,Complex.norm_real] using hW t ht hu x.1 x.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
