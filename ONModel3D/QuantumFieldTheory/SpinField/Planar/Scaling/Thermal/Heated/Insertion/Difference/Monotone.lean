module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row

/-! Reflection positivity makes the pairing of an observable with its mirror
image completely monotone in the distance. Hence every difference along the
reflected axis gains one power of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Detect (Row)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {F G : Observable} {r : ℕ}
    {i : Fin 3}

/-- The pairing with the mirror image below the origin. -/
def pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) (F : Observable) (t : ℕ) : ℝ :=
  ∫ σ, F σ * F (σ ∘ axisReflection i (-(t:ℤ))) ∂ν.toMeasure

private theorem sum_bound {f : ℕ → ℝ} (hf : ∀ s, f (s+1) ≤ f s) (n : ℕ) :
    (n:ℝ) * f n ≤ ∑ j ∈ Finset.range n, f j := by
  have ha := antitone_nat_of_succ_le hf
  have h := Finset.card_nsmul_le_sum (Finset.range n) f (f n)
    fun j hj => ha (Finset.mem_range.mp hj).le
  simpa using h

/-- Two gains from one second difference. -/
theorem second_gain {a a' : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s) (hm : ∀ s, a (s+1) ≤ a s)
    (h : ∀ s, a' s = a s - 2 * a (s+1) + a (s+2)) (hp : ∀ s, 0 ≤ a' s)
    (hm' : ∀ s, a' (s+1) ≤ a' s) (n : ℕ) : (n:ℝ)^2 * a' (n+n) ≤ a 0 := by
  let b (s : ℕ) := a s - a (s+1)
  have hb (s) : 0 ≤ b s := sub_nonneg.mpr (hm s)
  have hb' (s) : b s - b (s+1) = a' s := by
    rw [h]
    change a s - a (s+1) - (a (s+1) - a (s+1+1)) = _
    ring
  have hbm (s) : b (s+1) ≤ b s := by linarith only [hb' s,hp s]
  have h₁ : (n:ℝ) * a' (n+n) ≤ b n := by
    have h₀ := sum_bound (f := fun j => a' (n+j)) (fun s => hm' (n+s)) n
    have hs : ∑ j ∈ Finset.range n, a' (n+j) = b n - b (n+n) := by
      have he := Finset.sum_range_sub' (fun j => b (n+j)) n
      rw [add_zero] at he
      rw [← he]
      exact Finset.sum_congr rfl fun j _ => (hb' (n+j)).symm
    rw [hs] at h₀
    exact h₀.trans (sub_le_self _ (hb _))
  have h₂ : (n:ℝ) * b n ≤ a 0 := by
    refine (sum_bound hbm n).trans ?_
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (ha n)
  calc
    _ = (n:ℝ) * ((n:ℝ) * a' (n+n)) := by ring
    _ ≤ (n:ℝ) * b n := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)
    _ ≤ _ := h₂

private theorem local_continuous (hF : Continuous F) (hd : DependsOn F (box r : Set Site)) :
    IsLocalL2 ν.toMeasure (box r : Set Site) F :=
  ⟨hF.measurable,hF.memLp_of_hasCompactSupport (.of_compactSpace _),hd⟩

private theorem plane (i : Fin 3) (r : ℕ) :
    (box r : Set Site) ⊆ {x | -(2 * (r:ℤ)) ≤ (Normal.axis i).ht x} := by
  intro x hx
  have h := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1
  change -(2 * (r:ℤ)) ≤ (Normal.axis i).ht x
  simp
  omega

theorem pairing_eq (hF : Continuous F) (hm : ∫ σ, F σ ∂ν.toMeasure = 0) (i : Fin 3)
    (r s : ℕ) : pairing ν i F (2*r+s) =
      (Normal.axis i).pair ν.toMeasure (-(2*(r:ℤ))) F F s := by
  have hL {H : Observable} (hH : Continuous H) : MemLp H 2 ν.toMeasure :=
    hH.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hc : Continuous fun σ : SpinConfiguration 2 =>
      F (σ ∘ (Normal.axis i).mirror (-(2*(r:ℤ)) - s)) :=
    hF.comp (continuous_pi fun x => continuous_apply _)
  rw [Normal.pair]
  change _ = ProbabilityTheory.covariance F (fun σ => F (σ ∘ (Normal.axis i).mirror _)) ν.toMeasure
  rw [ProbabilityTheory.covariance_eq_sub (hL hF) (hL hc),hm,zero_mul,sub_zero,pairing]
  have he : -((2*r+s : ℕ):ℤ) = -(2*(r:ℤ)) - s := by push_cast; ring
  rw [he]
  simp only [Normal.axis_mirror]
  rfl

theorem pairing_nonneg (hν : Row β ν) (hF : Continuous F) (hd : DependsOn F (box r : Set Site))
    (hm : ∫ σ, F σ ∂ν.toMeasure = 0) (i : Fin 3) (s : ℕ) : 0 ≤ pairing ν i F (2*r+s) := by
  rw [pairing_eq hF hm]
  exact (Normal.axis i).pair_nonneg hν.reflected (Finset.finite_toSet _) (plane i r)
    (local_continuous hF hd) s

theorem pairing_antitone (hν : Row β ν) (hF : Continuous F)
    (hd : DependsOn F (box r : Set Site)) (hm : ∫ σ, F σ ∂ν.toMeasure = 0) (i : Fin 3) (s : ℕ) :
    pairing ν i F (2*r+(s+1)) ≤ pairing ν i F (2*r+s) := by
  rw [pairing_eq hF hm,pairing_eq hF hm]
  exact (Normal.axis i).pair_antitone hν.reflected (Finset.finite_toSet _) (plane i r)
    (local_continuous hF hd) (Nat.le_succ s)

theorem integral_move (hν : Row β ν) (hF : Continuous F) (a : Site) :
    ∫ σ, move a F σ ∂ν.toMeasure = ∫ σ, F σ ∂ν.toMeasure :=
  hν.integral_translate a hF.measurable

theorem step_mean (hν : Row β ν) (hF : Continuous F) (i : Fin 3) :
    ∫ σ, step i F σ ∂ν.toMeasure = 0 := by
  have hi {H : Observable} (hH : Continuous H) : Integrable H ν.toMeasure :=
    hH.integrable_of_hasCompactSupport (.of_compactSpace _)
  change ∫ σ, (move _ F σ - F σ) ∂ν.toMeasure = 0
  rw [integral_sub (hi (move_continuous hF _)) (hi hF),integral_move hν hF,sub_self]

theorem iterate_mean (hν : Row β ν) (hF : Continuous F) (hm : ∫ σ, F σ ∂ν.toMeasure = 0)
    (i : Fin 3) (n : ℕ) : ∫ σ, (step i)^[n] F σ ∂ν.toMeasure = 0 := by
  cases n with
  | zero => exact hm
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact step_mean hν (iterate_continuous hF i n) i

theorem several_mean (hν : Row β ν) (hF : Continuous F) (hm : ∫ σ, F σ ∂ν.toMeasure = 0)
    (α : Fin 3 → ℕ) : ∫ σ, several α F σ ∂ν.toMeasure = 0 :=
  iterate_mean hν (iterate_continuous (iterate_continuous hF _ _) _ _)
    (iterate_mean hν (iterate_continuous hF _ _) (iterate_mean hν hF hm _ _) _ _) _ _

private theorem mirror_move (i : Fin 3) (t : ℤ) (σ : SpinConfiguration 2) :
    moveSpin (Pi.single i 1) (σ ∘ axisReflection i t) = σ ∘ axisReflection i (t-1) := by
  funext x
  change σ (axisReflection i t (Pi.single i 1 + x)) = σ (axisReflection i (t-1) x)
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [axisReflection]
    ring_nf
  simp [axisReflection,hj]

private theorem move_mirror (i : Fin 3) (t : ℤ) (σ : SpinConfiguration 2) :
    moveSpin (-Pi.single i 1) σ ∘ axisReflection i t = σ ∘ axisReflection i (t-1) := by
  funext x
  change σ (-Pi.single i 1 + axisReflection i t x) = σ (axisReflection i (t-1) x)
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [axisReflection]
    ring_nf
  simp [axisReflection,hj]

theorem pairing_step (hν : Row β ν) (hF : Continuous F) (i : Fin 3) (t : ℕ) :
    pairing ν i (step i F) t =
      pairing ν i F t - 2 * pairing ν i F (t+1) + pairing ν i F (t+2) := by
  let R (s : ℕ) (σ : SpinConfiguration 2) := F (σ ∘ axisReflection i (-(s:ℤ)))
  have hR (s) : Continuous (R s) := hF.comp (continuous_pi fun x => continuous_apply _)
  let T := move (Pi.single i 1) F
  have hT : Continuous T := move_continuous hF _
  have hi {H : Observable} (hH : Continuous H) : Integrable H ν.toMeasure :=
    hH.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs (s : ℕ) : ∫ σ, T σ * R s σ ∂ν.toMeasure = pairing ν i F (s+1) := by
    have hc : Continuous fun σ => F σ * R (s+1) σ := hF.mul (hR _)
    rw [pairing,← integral_move hν hc (Pi.single i 1)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change F _ * F (σ ∘ _) = F _ * F (moveSpin (Pi.single i 1) σ ∘ _)
    have h := move_mirror i (-(s:ℤ)) (moveSpin (Pi.single i 1) σ)
    have hz : moveSpin (-Pi.single i 1) (moveSpin (Pi.single i 1) σ) = σ := by
      funext x
      change σ (Pi.single i 1 + (-Pi.single i 1 + x)) = σ x
      rw [add_neg_cancel_left]
    rw [hz] at h
    rw [h]
    congr 3
    push_cast
    ring_nf
  have hstep (σ) : step i F (σ ∘ axisReflection i (-(t:ℤ))) = R (t+1) σ - R t σ := by
    change F (moveSpin _ (σ ∘ _)) - F (σ ∘ _) = _
    rw [mirror_move]
    have he : -(t:ℤ) - 1 = -((t+1 : ℕ):ℤ) := by push_cast; ring
    rw [he]
  have he (σ) : step i F σ * step i F (σ ∘ axisReflection i (-(t:ℤ))) =
      (T σ * R (t+1) σ - T σ * R t σ) - (F σ * R (t+1) σ - F σ * R t σ) := by
    rw [hstep]
    change (T σ - F σ) * _ = _
    ring
  have hI₁ (s) : Integrable (fun σ => T σ * R s σ) ν.toMeasure := hi (hT.mul (hR s))
  have hI₂ (s) : Integrable (fun σ => F σ * R s σ) ν.toMeasure := hi (hF.mul (hR s))
  have hI₃ : Integrable (fun σ => T σ * R (t+1) σ - T σ * R t σ) ν.toMeasure :=
    (hI₁ _).sub (hI₁ _)
  have hI₄ : Integrable (fun σ => F σ * R (t+1) σ - F σ * R t σ) ν.toMeasure :=
    (hI₂ _).sub (hI₂ _)
  rw [pairing]
  simp only [he]
  rw [integral_sub hI₃ hI₄,integral_sub (hI₁ _) (hI₁ _),integral_sub (hI₂ _) (hI₂ _)]
  change (∫ σ, T σ * R (t+1) σ ∂ν.toMeasure - ∫ σ, T σ * R t σ ∂ν.toMeasure) -
    (pairing ν i F (t+1) - pairing ν i F t) = _
  rw [hs,hs]
  ring

/-- Every pair of differences gains two powers. -/
theorem pairing_gain (hν : Row β ν) (hF : Continuous F) (hd : DependsOn F (box r : Set Site))
    (hm : ∫ σ, F σ ∂ν.toMeasure = 0) (i : Fin 3) (c n : ℕ) {t : ℕ} (ht : 2*(r+c) ≤ t) :
    (n:ℝ)^(2*c) * pairing ν i ((step i)^[c] F) (t + 2*c*n) ≤ pairing ν i F t := by
  induction c generalizing F r t with
  | zero => simp
  | succ c ih =>
    have hF' := step_continuous hF i
    have hd' := step_depends hd i
    have hm' := step_mean hν hF i
    have h₁ := ih hF' hd' hm' (t := t + 2*n) (by omega)
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 2*(r+1) ≤ t by omega)
    have h₂ := second_gain (a := fun j => pairing ν i F (t+j))
      (a' := fun j => pairing ν i (step i F) (t+j))
      (fun j => by
        have := pairing_nonneg hν hF hd hm i (t-2*r+j)
        rwa [show 2*r+(t-2*r+j) = t+j by omega] at this)
      (fun j => by
        have := pairing_antitone hν hF hd hm i (t-2*r+j)
        rwa [show 2*r+(t-2*r+j) = t+j by omega,show 2*r+(t-2*r+j+1) = t+(j+1) by omega] at this)
      (fun j => pairing_step hν hF i (t+j))
      (fun j => by
        have := pairing_nonneg hν hF' hd' hm' i (s+j)
        rwa [show 2*(r+1)+(s+j) = t+j by omega] at this)
      (fun j => by
        have := pairing_antitone hν hF' hd' hm' i (s+j)
        rwa [show 2*(r+1)+(s+j) = t+j by omega,show 2*(r+1)+(s+j+1) = t+(j+1) by omega] at this) n
    rw [Function.iterate_succ_apply]
    have he : t + 2*(c+1)*n = t + 2*n + 2*c*n := by ring
    have he' : t + (n+n) = t + 2*n := by ring
    rw [he,show 2*(c+1) = 2*c+2 by ring,pow_add]
    simp only [he',add_zero] at h₂
    calc
      _ = (n:ℝ)^2 * ((n:ℝ)^(2*c) * pairing ν i ((step i)^[c] (step i F)) (t+2*n+2*c*n)) := by ring
      _ ≤ (n:ℝ)^2 * pairing ν i (step i F) (t+2*n) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ ≤ _ := h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
