module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Weakening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Pair

/-! # The mixed model before the integration over amplitudes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

variable {Ω S T : Finset Site} (M : Model Ω S T) {p : ↥Ω → ℝ}
    {a b : ↥Ω} {i j : Fin 2} {δ : ℝ}

theorem amplitude_bound (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hd : Disjoint S T)
    (hc : Angle.UniformCross Ω S T δ) (ha : a.val ∈ S) (hb : b.val ∈ T) (i j : Fin 2) :
    PairBound (region Ω S ∪ region Ω T) (M.start i) (M.stop i) (M.start j) (M.stop j)
      (M.coupling p i) (M.coupling p j) a b (2 * δ) := by
  let c := collapse (region Ω S) (region Ω T) a b
  have h₁ : c ∘ M.start i = c ∘ Angle.start Ω :=
    funext fun e => collapse_owner M hd a b i (Angle.start Ω e)
  have h₂ : c ∘ M.stop i = c ∘ Angle.stop Ω :=
    funext fun e => collapse_owner M hd a b i (Angle.stop Ω e)
  have ha' : a ∈ region Ω S := mem_region.mpr ha
  have hb' : b ∈ region Ω T := mem_region.mpr hb
  have hd' := region_disjoint (Ω := Ω) hd
  refine compare_retract (π := c) (collapse_idem hd' ha' hb') (collapse_left ha')
    (collapse_right hd' hb') (coupling_nonneg M hp i) (coupling_le M hp i)
    (erased_nonneg hp S T) (erased_le M hp j) ?_ ?_
  · intro u
    funext e
    simp only [bondStrength, radius, Function.comp_apply, c, collapse_raised ha' hb']
  · rw [h₁, h₂]
    exact collapsed_pair hd' ha' hb' (fun e h => M.inside j _ (noend h))
      (fun e h => M.inside j _ (noend h)) (enlarged_nonneg hp S T) (enlarged_cross hp hd hc)

theorem spin_bound (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hd : Disjoint S T)
    (hc : Angle.UniformCross Ω S T δ) (ha : a.val ∈ S) (hb : b.val ∈ T) (hij : i ≠ j) :
    (∫ u, M.partition p u * M.pair p i a b u ∂reference 2 Ω) ≤
      (2 * δ) * ∫ u, M.partition p u ∂reference 2 Ω := by
  let D := region Ω S ∪ region Ω T
  let F := density D (M.start i) (M.stop i) (M.start j) (M.stop j)
    (M.coupling p i) (M.coupling p j)
  let G := fun u => signReading (M.start i) (M.stop i) (M.coupling p i)
    ![a, b] (raised D u)
  have hF : Continuous F :=
    ((raised_block D (sign_block (M.start i) (M.stop i) (M.coupling p i)
      (coupling_nonneg M hp i))).combine
      (raised_block D (sign_block (M.start j) (M.stop j) (M.coupling p j)
        (coupling_nonneg M hp j)))).continuous
  have hG : Continuous G :=
    (continuous_signReading _ _ _ _).comp (continuous_raised _)
  simp only [partition_density M p hij, Model.pair, amplitude_eq]
  change (∫ u, F (coordinate i u) * G (coordinate i u) ∂reference 2 Ω) ≤
    (2 * δ) * ∫ u, F (coordinate i u) ∂reference 2 Ω
  rw [integral_mean i (hF.fun_mul hG), integral_mean i hF]
  exact amplitude_bound M hp hd hc ha hb i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
