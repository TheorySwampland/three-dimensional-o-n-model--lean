module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Pair.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition

/-! A connection of either colour costs the transverse response of the
same graph at the current temperature, after any sequence of shrinkings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Pair

open Critical.AxialComparison
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory NonGaussian
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm.Band
open Sign Sign.Partition
open Stress.Fixed.Gap.Arm.Band.Path (Node sum sum_one sum_empty)

variable {Ω S T : Finset Site} {d δ : ℝ} {p : Node Ω → ℝ}
    {a b : ↥Ω} {i j : Fin 2}

theorem amplitude (M : Model Ω S T) (hd : 0 ≤ d) (hp : Capped d S T p)
    (hs : Disjoint S T) (hc : Response (betaChi * d * d) Ω S T δ)
    (ha : a.val ∈ S) (hb : b.val ∈ T) (i j : Fin 2) :
    let N := reduced M hp.legal
    let q := common S T p
    PairBound (region Ω S ∪ region Ω T) (N.start i) (N.stop i) (N.start j) (N.stop j)
      (N.coupling q i) (N.coupling q j) a b (2 * δ) := by
  intro N q
  let c := collapse (region Ω S) (region Ω T) a b
  have h₁ : c ∘ N.start i = c ∘ Angle.start Ω :=
    funext fun e => collapse_owner N hs a b i (Angle.start Ω e)
  have h₂ : c ∘ N.stop i = c ∘ Angle.stop Ω :=
    funext fun e => collapse_owner N hs a b i (Angle.stop Ω e)
  have ha' : a ∈ region Ω S := mem_region.mpr ha
  have hb' : b ∈ region Ω T := mem_region.mpr hb
  have hs' := region_disjoint (Ω := Ω) hs
  refine compare_retract (π := c) (collapse_idem hs' ha' hb') (collapse_left ha')
    (collapse_right hs' hb') (coupling_nonneg N (common_bound hp.legal) i)
    (Pair.coupling_le M hd hp i) (fun e => ite_nonneg le_rfl (full_nonneg hd hp e))
    (Pair.erased_le M hp j) ?_ ?_
  · intro u
    funext e
    simp only [bondStrength, radius, Function.comp_apply, c, collapse_raised ha' hb']
  rw [h₁, h₂]
  refine collapsed_pair hs' ha' hb' (fun e h => N.inside j _ (noend h))
    (fun e h => N.inside j _ (noend h)) (full_nonneg hd hp) ?_
  intro t ht
  rw [Angle.pinField_region, Angle.pinField_region]
  have hn (D : Finset Site) : 0 ≤ Angle.supported Ω D t := fun _ => ite_nonneg ht.le le_rfl
  refine (Angle.cross_mono _ _ (full_nonneg hd hp) (full_le hd hp)
    (hn S) (hn T) le_rfl le_rfl ?_).trans (hc t ht)
  intro x
  by_cases hx : x.val ∈ S
  · simp [Angle.supported, Finset.disjoint_left.mp hs hx]
  · simp [Angle.supported, hx]

private theorem integrate (M : Model Ω S T) {q : ↥Ω → ℝ}
    (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) (hij : i ≠ j)
    (h : PairBound (region Ω S ∪ region Ω T) (M.start i) (M.stop i) (M.start j) (M.stop j)
      (M.coupling q i) (M.coupling q j) a b δ) :
    (∫ u, M.partition q u * M.pair q i a b u ∂reference 2 Ω) ≤
      δ * ∫ u, M.partition q u ∂reference 2 Ω := by
  let D := region Ω S ∪ region Ω T
  let F := density D (M.start i) (M.stop i) (M.start j) (M.stop j)
    (M.coupling q i) (M.coupling q j)
  let G := fun u => signReading (M.start i) (M.stop i) (M.coupling q i)
    ![a, b] (raised D u)
  have hF : Continuous F :=
    ((raised_block D (sign_block (M.start i) (M.stop i) (M.coupling q i)
      (coupling_nonneg M hq i))).combine
      (raised_block D (sign_block (M.start j) (M.stop j) (M.coupling q j)
        (coupling_nonneg M hq j)))).continuous
  have hG : Continuous G :=
    (continuous_signReading _ _ _ _).comp (continuous_raised _)
  simp only [partition_density M q hij, Model.pair, amplitude_eq]
  change (∫ u, F (coordinate i u) * G (coordinate i u) ∂reference 2 Ω) ≤
    δ * ∫ u, F (coordinate i u) ∂reference 2 Ω
  rw [integral_mean i (hF.fun_mul hG), integral_mean i hF]
  exact h

theorem bound (M : Model Ω S T) (hd : 0 ≤ d) (hp : Capped d S T p)
    (hs : Disjoint S T) (hc : Response (betaChi * d * d) Ω S T δ)
    (i : Fin 2) (ha : a.val ∈ S) (hb : b.val ∈ T) :
    sum M p [((i,a),(i,b))] ≤ 2 * δ * sum M p [] := by
  rw [sum_one M hp.legal i ha hb, sum_empty M hp.legal]
  obtain ⟨j,hj⟩ := exists_ne i
  exact integrate _ (common_bound hp.legal) hj.symm (amplitude M hd hp hs hc ha hb i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Pair
end
