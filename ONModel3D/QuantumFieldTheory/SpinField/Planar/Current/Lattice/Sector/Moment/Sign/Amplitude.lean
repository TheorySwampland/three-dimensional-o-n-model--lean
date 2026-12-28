module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign.Griffiths
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Mixed

/-!
# The two collapsed pairs are negatively correlated

The pair of the first color increases with the amplitudes of that color and
the pair of the second color decreases. The amplitudes at the two ends are
held fixed. Then both pairs together cost the square of a single one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign

open Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Band.Sign
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval
open Stress.Fixed.Construction.WallGate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T D : Finset V} {a b : V} {x y : E → V} {J : E → ℝ} {δ : ℝ}

/-- The amplitude held on D. -/
def held (D : Finset V) (c : V → I) (i : V) : ℝ := if i ∈ D then radius c i else 1

def heldCoupling (D : Finset V) (c : V → I) (x y : E → V) (J : E → ℝ) (e : E) : ℝ :=
  J e * (held D c (x e) * held D c (y e))

omit [Fintype V] in
theorem held_mem (D : Finset V) (c : V → I) (i : V) : 0 ≤ held D c i ∧ held D c i ≤ 1 := by
  unfold held
  split
  · exact ⟨radius_nonneg _ _, Real.sqrt_le_one.mpr (c i).property.2⟩
  · exact ⟨zero_le_one, le_rfl⟩

omit [Fintype V] [Fintype E] in
theorem heldCoupling_nonneg (hJ : 0 ≤ J) (c : V → I) : 0 ≤ heldCoupling D c x y J := fun e =>
  mul_nonneg (hJ e) (mul_nonneg (held_mem D c _).1 (held_mem D c _).1)

omit [Fintype V] [Fintype E] in
theorem heldCoupling_le (hJ : 0 ≤ J) (c : V → I) : heldCoupling D c x y J ≤ J := fun e =>
  mul_le_of_le_one_right (hJ e)
    ((mul_le_of_le_one_right (held_mem D c _).1 (held_mem D c _).2).trans (held_mem D c _).2)

omit [Fintype V] [Fintype E] in
theorem mix_strength (D : Finset V) (c u : V → I) :
    bondStrength x y J (mix D c u) = bondStrength x y (heldCoupling D c x y J) (raised D u) := by
  have h (i : V) : radius (mix D c u) i = held D c i * radius (raised D u) i := by
    by_cases hi : i ∈ D <;> simp [radius, mix, held, raised, hi]
  funext e
  simp only [bondStrength, heldCoupling, h]
  ring

/-- The weight of the amplitudes, one sign partition for each color. -/
def weight (x y : E → V) (J : E → ℝ) (w : V → I) : ℝ :=
  signPartition x y J w * signPartition x y J (otherBlock w)

theorem weight_other (w : V → I) : weight x y J (otherBlock w) = weight x y J w := by
  rw [weight, weight, otherBlock_twice, mul_comm]

/-- The collapsed pair of the first color at given amplitudes. -/
def pairAt (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V) (w : V → I) : ℝ :=
  collapsed (collapse S T a b) x y (bondStrength x y J w) a b

theorem pairAt_mix (ha : a ∈ S) (hb : b ∈ T) (c u : V → I) :
    pairAt S T x y J a b (mix (S ∪ T) c u) =
      signReading (collapse S T a b ∘ x) (collapse S T a b ∘ y)
        (heldCoupling (S ∪ T) c x y J) ![a, b] (raised (S ∪ T) u) := by
  have h : bondStrength (collapse S T a b ∘ x) (collapse S T a b ∘ y)
      (heldCoupling (S ∪ T) c x y J) (raised (S ∪ T) u) =
      bondStrength x y (heldCoupling (S ∪ T) c x y J) (raised (S ∪ T) u) := by
    funext e
    simp only [bondStrength, radius, Function.comp_apply, collapse_raised ha hb]
  have hr : ∏ i, radius (raised (S ∪ T) u) (![a, b] i) = 1 := by
    simp [Fin.prod_univ_two, radius, raised, ha, hb]
  rw [pairAt, mix_strength, signReading, h, hr, one_mul, collapsed]

theorem weight_mix (c u : V → I) :
    weight x y J (mix D c u) =
      density D x y x y (heldCoupling D c x y J) (heldCoupling D (otherBlock c) x y J) u := by
  rw [weight, density, mix_other]
  simp only [signPartition, mix_strength]

theorem mix_block (hJ : 0 ≤ J) (c : V → I) :
    BlockPartition (fun u => weight x y J (mix D c u)) := by
  simp only [weight_mix]
  exact (raised_block D (sign_block x y _ (heldCoupling_nonneg hJ c))).combine
    (raised_block D (sign_block x y _ (heldCoupling_nonneg hJ (otherBlock c))))

theorem first_pair (hd : Disjoint S T) (ha : a ∈ S) (hb : b ∈ T) (hJ : 0 ≤ J)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ)
    (c : V → I) :
    mean (fun u => weight x y J (mix (S ∪ T) c u) * pairAt S T x y J a b (mix (S ∪ T) c u)) ≤
      2 * δ * mean (fun u => weight x y J (mix (S ∪ T) c u)) := by
  let π := collapse S T a b
  have hn := heldCoupling_nonneg (D := S ∪ T) (x := x) (y := y) hJ c
  have hn' := heldCoupling_nonneg (D := S ∪ T) (x := x) (y := y) hJ (otherBlock c)
  have hl := heldCoupling_le (D := S ∪ T) (x := x) (y := y) hJ c
  have hR : 0 ≤ eraseEnds (S ∪ T) x y J := fun e => by
    unfold eraseEnds
    split
    · exact le_rfl
    · exact hJ e
  have hL : eraseEnds (S ∪ T) x y J ≤ heldCoupling (S ∪ T) (otherBlock c) x y J := fun e => by
    unfold eraseEnds
    split
    · exact hn' e
    · next h =>
      rw [not_or] at h
      simp [heldCoupling, held, h.1, h.2]
  have he (u : V → I) : bondStrength (π ∘ x) (π ∘ y) J (raised (S ∪ T) u) =
      bondStrength x y J (raised (S ∪ T) u) := by
    funext e
    simp only [bondStrength, radius, Function.comp_apply, π, collapse_raised ha hb]
  have h₁ := raised_block (S ∪ T) (sign_block x y _ hn)
  have h₂ := raised_block (S ∪ T) (sign_block x y _ hn')
  have h₃ := raised_block (S ∪ T) (sign_block (π ∘ x) (π ∘ y) J hJ)
  have h₄ := raised_block (S ∪ T) (sign_block x y _ hR)
  have hp := collapsed_pair hd ha hb (X := x) (Y := y) (fun _ _ => rfl) (fun _ _ => rfl) hJ hc
  simp only [weight_mix, pairAt_mix ha hb]
  refine transfer (h₁.combine h₂) (h₃.combine h₄)
    (combine_ratio h₁ h₂ h₃ h₄ (first_ratio (collapse_idem hd ha hb) hn hl he)
      ((enlarge_ratio x y hR hL).comp (monotone_raised _)))
    ((continuous_signReading _ _ _ ![a, b]).comp (continuous_raised _))
    ((continuous_signReading (π ∘ x) (π ∘ y) J ![a, b]).comp (continuous_raised _))
    ((monotone_signReading _ _ _ hn ![a, b]).comp (monotone_raised _)) (fun u => ?_) hp
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => radius_nonneg _ _)
  exact sign_expectation_mono _ (bondStrength_nonneg _ _ hn _)
    (fun e => mul_le_mul_of_nonneg_right (hl e)
      (mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _))) _

theorem continuous_weight : Continuous (weight x y J) :=
  (continuous_sign_numerator x y J 0).mul
    ((continuous_sign_numerator x y J 0).comp continuous_otherBlock)

theorem continuous_pairAt : Continuous (pairAt S T x y J a b) := by
  have h (q : V → ℕ) : Continuous fun w => numerator Finset.univ
      (bondPower (collapse S T a b ∘ x) (collapse S T a b ∘ y)) (bondStrength x y J w) q := by
    unfold numerator boltzmann
    refine continuous_finsetSum _ fun _ _ => Continuous.mul_const ?_ _
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun e _ => ?_)
    exact ((continuous_apply e).comp (continuous_bondStrength x y J)).mul_const _
  exact (h _).div (h 0) fun w =>
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _).ne'

theorem both_pairs (hd : Disjoint S T) (ha : a ∈ S) (hb : b ∈ T) (hJ : 0 ≤ J) (hδ : 0 ≤ δ)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ)
    (c : V → I) :
    mean (fun u => weight x y J (mix (S ∪ T) c u) * (pairAt S T x y J a b (mix (S ∪ T) c u) *
      pairAt S T x y J a b (otherBlock (mix (S ∪ T) c u)))) ≤
      (2 * δ)^2 * mean (fun u => weight x y J (mix (S ∪ T) c u)) := by
  let W := fun u => weight x y J (mix (S ∪ T) c u)
  let A := fun u => pairAt S T x y J a b (mix (S ∪ T) c u)
  let B := fun u => pairAt S T x y J a b (otherBlock (mix (S ∪ T) c u))
  have hW : BlockPartition W := mix_block hJ c
  have hA : A = fun u => signReading (collapse S T a b ∘ x) (collapse S T a b ∘ y)
      (heldCoupling (S ∪ T) c x y J) ![a, b] (raised (S ∪ T) u) := funext (pairAt_mix ha hb c)
  have hB : B = fun u => signReading (collapse S T a b ∘ x) (collapse S T a b ∘ y)
      (heldCoupling (S ∪ T) (otherBlock c) x y J) ![a, b] (raised (S ∪ T) (otherBlock u)) :=
    funext fun u => by simp only [B, mix_other, pairAt_mix ha hb]
  have hA' : Continuous A := by
    rw [hA]
    exact (continuous_signReading _ _ _ ![a, b]).comp (continuous_raised _)
  have hB' : Continuous B := by
    rw [hB]
    exact (continuous_signReading _ _ _ ![a, b]).comp
      ((continuous_raised _).comp continuous_otherBlock)
  have hm : Monotone A := by
    rw [hA]
    exact (monotone_signReading _ _ _ (heldCoupling_nonneg hJ c) ![a, b]).comp (monotone_raised _)
  have hm' : Antitone B := by
    rw [hB]
    exact ((monotone_signReading _ _ _ (heldCoupling_nonneg hJ (otherBlock c)) ![a, b]).comp
      (monotone_raised _)).comp_antitone antitone_otherBlock
  have h₀ := Critical.AmplitudeGrid.opposite amplitudePrior hW.continuous hA' hB'
    (fun u => (hW.pos u).le) hW.lattice hm hm'
  have h₁ : mean (fun u => A u * W u) ≤ 2 * δ * mean W := by
    simpa only [mul_comm (A _)] using first_pair hd ha hb hJ hc c
  have h₂ : mean (fun u => B u * W u) ≤ 2 * δ * mean W := by
    have h := first_pair hd ha hb hJ hc (otherBlock c)
    have he : mean (fun u => weight x y J (mix (S ∪ T) (otherBlock c) u) *
        pairAt S T x y J a b (mix (S ∪ T) (otherBlock c) u)) = mean (fun u => B u * W u) := by
      rw [← mean_other]
      · refine congrArg mean (funext fun u => ?_)
        simp only [← mix_other, weight_other, B, W, mul_comm]
      · have h₃ := (mix_block (D := S ∪ T) (x := x) (y := y) hJ (otherBlock c)).continuous
        refine h₃.mul ?_
        simp only [pairAt_mix ha hb]
        exact (continuous_signReading _ _ _ ![a, b]).comp (continuous_raised _)
    have he' : mean (fun u => weight x y J (mix (S ∪ T) (otherBlock c) u)) = mean W := by
      rw [← mean_other (mix_block (D := S ∪ T) (x := x) (y := y) hJ (otherBlock c)).continuous]
      refine congrArg mean (funext fun u => ?_)
      simp only [← mix_other, weight_other, W]
    rwa [he, he'] at h
  have hp := mean_pos hW
  have hn : 0 ≤ mean (fun u => B u * W u) := integral_nonneg fun u => by
    refine mul_nonneg ?_ (hW.pos u).le
    rw [hB]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => radius_nonneg _ _)
      (sign_expectation_nonneg _ (bondStrength_nonneg _ _
        (heldCoupling_nonneg hJ (otherBlock c)) _) _)
  refine le_of_mul_le_mul_left ?_ hp
  calc
    _ = mean W * mean (fun u => A u * B u * W u) :=
      congrArg (mean W * mean ·) (funext fun u => mul_comm _ _)
    _ ≤ mean (fun u => A u * W u) * mean (fun u => B u * W u) := h₀
    _ ≤ (2 * δ * mean W) * (2 * δ * mean W) := mul_le_mul h₁ h₂ hn (by positivity)
    _ = _ := by ring

/-- Both collapsed pairs, averaged over all amplitudes. -/
theorem both_mean (hd : Disjoint S T) (ha : a ∈ S) (hb : b ∈ T) (hJ : 0 ≤ J) (hδ : 0 ≤ δ)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ) :
    mean (fun w => weight x y J w * (pairAt S T x y J a b w *
      pairAt S T x y J a b (otherBlock w))) ≤ (2 * δ)^2 * mean (weight x y J) := by
  have hp := continuous_pairAt (x := x) (y := y) (J := J) (S := S) (T := T) (a := a) (b := b)
  have hw := continuous_weight (x := x) (y := y) (J := J)
  have hz : Continuous (fun w => weight x y J w * (pairAt S T x y J a b w *
      pairAt S T x y J a b (otherBlock w))) := hw.mul (hp.mul (hp.comp continuous_otherBlock))
  rw [← mean_mix (S ∪ T) hz, ← mean_mix (S ∪ T) hw, mean, mean, ← integral_const_mul]
  have hi {F : (V → I) → ℝ} (hF : Continuous F) :
      Integrable (fun c => mean (fun u => F (mix (S ∪ T) c u)))
        (Measure.pi fun _ => amplitudePrior) :=
    (((hF.comp (continuous_mix (S ∪ T))).integrable_of_hasCompactSupport
      (μ := (Measure.pi fun _ => amplitudePrior).prod (Measure.pi fun _ => amplitudePrior))
      (.of_compactSpace _))).integral_prod_left
  exact integral_mono (hi hz)
    ((hi hw).const_mul _) (both_pairs hd ha hb hJ hδ hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign
end
