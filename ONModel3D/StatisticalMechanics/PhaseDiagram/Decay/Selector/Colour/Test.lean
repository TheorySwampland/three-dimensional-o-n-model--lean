module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Flip

/-! Finite linear combinations of words. Their reflected second moments
converge to the quadratic form of the mirrored means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark (Masses Converges)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D R b n g : ℕ} {h : Threshold.BoundaryState β ν}
  {M : Masses} {A : Filter (ℕ × ℕ)} (E : Frame N)

/-- The condition on a word in reflection positivity. -/
def Valid (D b g : ℕ) (w : Word) : Prop :=
  Apart w.place ∧ ∀ v, w.place v ∈ half D b g ∧ w.charge v ≠ 0

theorem Valid.cube {w : Word} (hw : Valid D b g w) (v) : w.place v ∈ Fat.cube D g :=
  (mem_filter.mp (hw.2 v).1).1

def observable (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R g : ℕ)
    (w : Word) : SpinConfiguration N → ℂ := doubles E i j ν D R g w.place w.charge univ

theorem continuous_observable (D R g : ℕ) (w : Word) : Continuous (observable E i j ν D R g w) :=
  continuous_doubles E _ _ _ _ _ _

theorem tendsto_mirrored (hij : i ≠ j) (hA : A ≤ State.lattice) (hm : Converges h i j D A M)
    {w w' : Word} (hw : Valid D b g w) (hw' : Valid D b g w') :
    Tendsto (fun r : ℕ × ℕ => ∫ s, observable E i j ν D r.1 g w s *
      conj (observable E i j ν D r.1 g w' (s ∘ flip)) ∂ν.toMeasure)
      A (𝓝 (mirrored M g w w' : ℂ)) := by
  let z := Sum.elim w.place (fun v => mirror (w'.place v))
  let c := Sum.elim w.charge (fun v => -w'.charge v)
  have hz : ∀ v, z v ∈ cube D g := Sum.rec hw.cube fun v => mirror_cube (hw'.cube v)
  have hc : ∀ v, c v ≠ 0 := Sum.rec (fun v => (hw.2 v).2) fun v => neg_ne_zero.mpr (hw'.2 v).2
  refine (tendsto_doubles E hij hA hm hz hc).congr fun r => ?_
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [observable, doubles, Fintype.prod_sum_type, z, c, Sum.elim_inl, Sum.elim_inr,
    map_prod, flip_tensor]

/-- A real linear combination of the observables. -/
def test (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R g : ℕ)
    (a : Fin n → ℝ) (w : Fin n → Word) (s : SpinConfiguration N) : ℂ :=
  ∑ k, (a k : ℂ) * observable E i j ν D R g (w k) s

theorem continuous_test (D R g : ℕ) (a : Fin n → ℝ) (w : Fin n → Word) :
    Continuous (test E i j ν D R g a w) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_observable E _ _ _ (w k))

theorem continuous_reflect {X : SpinConfiguration N → ℂ} (hX : Continuous X) :
    Continuous fun s : SpinConfiguration N => conj (X (s ∘ flip)) :=
  Complex.continuous_conj.comp (hX.comp (continuous_pi fun x => continuous_apply (flip x)))

theorem tendsto_test (hij : i ≠ j) (hA : A ≤ State.lattice) (hm : Converges h i j D A M)
    (a : Fin n → ℝ) {w : Fin n → Word} (hw : ∀ k, Valid D b g (w k)) :
    Tendsto (fun r : ℕ × ℕ => ∫ s, test E i j ν D r.1 g a w s *
      conj (test E i j ν D r.1 g a w (s ∘ flip)) ∂ν.toMeasure)
      A (𝓝 ((∑ k, ∑ l, a k * a l * mirrored M g (w k) (w l) : ℝ) : ℂ)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  refine (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
    (tendsto_mirrored E hij hA hm (hw k) (hw l)).const_mul ((a k : ℂ) * a l)).congr fun r => ?_
  simp only [test, map_sum, map_mul, Complex.conj_ofReal]
  exact (bilinear ν (fun k => a k) (fun k => a k) (fun k => continuous_observable E _ _ _ (w k))
    (fun k => continuous_reflect (continuous_observable E _ _ _ (w k)))).symm

theorem integral_test (a : Fin n → ℝ) (w : Fin n → Word)
    {X : SpinConfiguration N → ℂ} (hX : Continuous X) :
    (∫ s, test E i j ν D R g a w s * X s ∂ν.toMeasure) =
      ∑ k, (a k : ℂ) * ∫ s, observable E i j ν D R g (w k) s * X s ∂ν.toMeasure := by
  simp only [test, sum_mul, mul_assoc]
  rw [integral_finsetSum _ ?_]
  · exact sum_congr rfl fun _ _ => integral_const_mul _ _
  · exact fun k _ => (continuous_const.mul ((continuous_observable E _ _ _ (w k)).mul hX)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
