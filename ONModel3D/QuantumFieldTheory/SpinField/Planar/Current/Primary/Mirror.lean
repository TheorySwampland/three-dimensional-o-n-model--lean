module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Positive

/-!
# The mirror pairing of words with currents

The two words are joined into one list of currents and spins. At a
common width the joined pairs separate into a product of coefficients
and one spin pairing. Positivity then follows for the limits.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open Stress.Conservation (frame frame_time frame_twice)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}

/-- Currents along unit vectors and spins at positive times. -/
structure PairWord where
  C : Type
  S : Type
  [finiteC : Fintype C]
  [finiteS : Fintype S]
  [decidable : DecidableEq C]
  v : C → Point 2
  t : S → Fin 2
  x : C ⊕ S → Point 2
  unit : ∀ c, radius (v c) = 1
  distinct : Injective x
  positive : ∀ k, 0 < x k 0

attribute [instance] PairWord.finiteC PairWord.finiteS PairWord.decidable

variable (a b : PairWord)

def joinPoint : (a.C ⊕ b.C) ⊕ (a.S ⊕ b.S) → Point 2 :=
  Sum.elim (Sum.elim (fun c => frame.mulVec (a.x (.inl c))) fun c => b.x (.inl c))
    (Sum.elim (fun s => frame.mulVec (a.x (.inr s))) fun s => b.x (.inr s))

def joinVector : a.C ⊕ b.C → Point 2 := Sum.elim (fun c => frame.mulVec (a.v c)) b.v

def joinSpin : a.S ⊕ b.S → Fin 2 := Sum.elim a.t b.t

/-- The limiting pairing of a reflected word with another word. -/
def mirrored (K : Kernel 2) (Δ B : ℝ) : ℝ :=
  value K Δ B (joinSpin a b) (joinVector a b) (joinPoint a b)

/-- Separate all ends and spins into the two words. -/
def separate : ((a.C ⊕ b.C) × Bool) ⊕ (a.S ⊕ b.S) ≃
    ((a.C × Bool) ⊕ a.S) ⊕ ((b.C × Bool) ⊕ b.S) where
  toFun := Sum.elim
    (fun p => Sum.elim (fun c => .inl (.inl (c, p.2))) (fun c => .inr (.inl (c, p.2))) p.1)
    (Sum.elim (fun s => .inl (.inr s)) fun s => .inr (.inr s))
  invFun := Sum.elim
    (Sum.elim (fun p => .inl (.inl p.1, p.2)) fun s => .inr (.inl s))
    (Sum.elim (fun p => .inl (.inr p.1, p.2)) fun s => .inr (.inr s))
  left_inv := by rintro (⟨c | c, s⟩ | s | s) <;> rfl
  right_inv := by rintro ((⟨c, s⟩ | s) | (⟨c, s⟩ | s)) <;> rfl

/-- All ends of the pairs of one word at the common half-width h. -/
def legs (h : ℝ) : (a.C × Bool) ⊕ a.S → Point 2 := ends a.v (fun _ => h) a.x

theorem ends_join (h : ℝ) : ends (joinVector a b) (fun _ => h) (joinPoint a b) =
    Sum.elim (fun k => frame.mulVec (legs a h k)) (legs b h) ∘ separate a b := by
  funext k
  rcases k with ⟨c | c, s⟩ | s | s
  · simp only [ends, legs, joinVector, joinPoint, separate, Equiv.coe_fn_mk, Function.comp_apply,
      Sum.elim_inl, Matrix.mulVec_add, Matrix.mulVec_smul]
  · rfl
  · rfl
  · rfl

theorem labels_join (s : a.C → Bool) (s' : b.C → Bool) :
    labels (Sum.elim s s') (joinSpin a b) =
      Sum.elim (labels s a.t) (labels s' b.t) ∘ separate a b := by
  funext k
  rcases k with ⟨c | c, s⟩ | s | s <;> rfl

/-- The coefficient of one order of the colors in every pair. -/
def amplitude (Δ B h : ℝ) (s : a.C → Bool) : ℝ :=
  (∏ _c : a.C, strength Δ B h) * ∏ c, sign (s c)

theorem packed_join (hK : Permutes K) (Δ B h : ℝ)
    (hi : Injective (Sum.elim (fun k => frame.mulVec (legs a h k)) (legs b h))) :
    packed K Δ B (joinVector a b) (fun _ => h) (joinSpin a b) (joinPoint a b) =
      ∑ s : a.C → Bool, ∑ s' : b.C → Bool, amplitude a Δ B h s * amplitude b Δ B h s' *
        word K (Sum.elim (labels s a.t) (labels s' b.t))
          (Sum.elim (fun k => frame.mulVec (legs a h k)) (legs b h)) := by
  have hw (s : a.C → Bool) (s' : b.C → Bool) :
      word K (labels (Sum.elim s s') (joinSpin a b))
        (ends (joinVector a b) (fun _ => h) (joinPoint a b)) =
      word K (Sum.elim (labels s a.t) (labels s' b.t))
        (Sum.elim (fun k => frame.mulVec (legs a h k)) (legs b h)) := by
    rw [ends_join, labels_join]
    exact word_congr hK hi (separate a b)
  rw [packed, ← (Equiv.sumArrowEquivProdArrow a.C b.C Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  change _ * ((∏ c, sign (Sum.elim s s' c)) * word K (labels (Sum.elim s s') (joinSpin a b)) _) = _
  rw [hw, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, amplitude]
  ring

theorem mirror_injective {ι κ : Type} {y : ι → Point 2} {y' : κ → Point 2} (hy : Injective y)
    (hy' : Injective y') (hp : ∀ k, 0 < y k 0) (hp' : ∀ k, 0 < y' k 0) :
    Injective (Sum.elim (fun k => frame.mulVec (y k)) y') := by
  refine Injective.sumElim ?_ hy' fun i j he => ?_
  · exact (show Involutive frame.mulVec from frame_twice).injective.comp hy
  · have ht := congrFun he 0
    rw [frame_time] at ht
    exact (lt_trans (neg_neg_of_pos (hp i)) (hp' j)).ne ht

theorem common_small (C : Type) [Fintype C] :
    Tendsto (fun (h : ℝ) (_ : C) => h) (𝓝[>] 0) (small C) :=
  tendsto_small fun _ => tendsto_id

theorem legs_eventually : ∀ᶠ h in 𝓝[>] (0 : ℝ), Injective (legs a h) ∧ ∀ k, 0 < legs a h k 0 := by
  refine ((common_small a.C).eventually (ends_eventually a.unit a.distinct)).and
    (eventually_all.mpr fun k => ?_)
  have hc : Continuous fun h : ℝ => legs a h k 0 := by
    rcases k with ⟨c, s⟩ | s
    · simp only [legs, ends, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · exact continuous_const
  have h₀ : 0 < legs a 0 k 0 := by
    rcases k with ⟨c, s⟩ | s
    · simpa [legs, ends] using a.positive (.inl c)
    · exact a.positive (.inr s)
  exact (hc.continuousAt.eventually_const_lt h₀).filter_mono nhdsWithin_le_nhds

/-- Reflection positivity for currents along unit vectors. -/
theorem mirrored_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    {J : Type} [Fintype J] (w : J → PairWord) (c : J → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * mirrored (w i) (w j) K Δ B := by
  have hK := permutes_of_conformal (Stress.magneticExtension_conformal hν hS h)
  have hθ : Stress.Conservation.frame.transpose * Stress.Conservation.frame = 1 := Stress.Conservation.frame_orthogonal
  have hl := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      ((value_tendsto hν hS h ht B (joinSpin (w i) (w j)) (v := joinVector (w i) (w j))
        (fun k => by
          rcases k with k | k
          · exact (Stress.Geometry.radius_mulVec hθ _).trans ((w i).unit k)
          · exact (w j).unit k) (x := joinPoint (w i) (w j)) (by
          have hm := mirror_injective (w i).distinct (w j).distinct (w i).positive (w j).positive
          have he : joinPoint (w i) (w j) =
              Sum.elim (fun k => frame.mulVec ((w i).x k)) (w j).x ∘
                Equiv.sumSumSumComm (w i).C (w j).C (w i).S (w j).S := by
            funext k
            rcases k with (k | k) | k | k <;> rfl
          rw [he]
          exact hm.comp (Equiv.injective _))).comp
            (common_small ((w i).C ⊕ (w j).C))).const_mul (c i * c j)
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_all.mpr fun j => legs_eventually (w j)] with t ht
  have hp := word_positive hν hS h (J := Σ j, (w j).C → Bool)
    (fun p => ((w p.1).C × Bool) ⊕ (w p.1).S) (fun p => labels p.2 (w p.1).t)
    (fun p => legs (w p.1) t) (fun p => (ht p.1).1) (fun p => (ht p.1).2)
    (fun p => c p.1 * amplitude (w p.1) Δ B t p.2)
  refine hp.trans_eq ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj (j : J) := packed_join (w i) (w j) hK Δ B t
    (mirror_injective (ht i).1 (ht j).1 (ht i).2 (ht j).2)
  simp only [Function.comp_apply, hj, Fintype.sum_sigma, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun s' _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
