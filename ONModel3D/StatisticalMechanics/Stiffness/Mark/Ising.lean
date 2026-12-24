module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.PathLinear
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.PathSmooth

/-! Ising signs with prescribed amplitudes in a field and the marked functions
of continuity/scalar-variance/transport.md, (5) and (6). The marked function
of the full field is the partition function times the mean sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function FixedCenter.Large.Wick
open scoped ContDiff

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {ℓ d e : V → ℝ}

/-- The field factor of the signs with amplitudes. -/
def pull (ℓ ξ : V → ℝ) : ℝ := Real.exp (∑ i, ℓ i * ξ i)

variable [DecidableEq V]

/-- The mean of a function of fair signs times the Ising weight with couplings
`J i j * a i * a j` and fields `ℓ i * a i`. -/
def signSum (J : V → V → ℝ) (ℓ : V → ℝ) (f : (V → ℤˣ) → ℝ) (a : V → ℝ) : ℝ :=
  (∑ s, f s * Real.exp (energy J (signed s a) + ∑ i, ℓ i * signed s a i)) / 2 ^ Fintype.card V

/-- The Ising partition function `Z(a)`. -/
def mass (J : V → V → ℝ) (ℓ a : V → ℝ) : ℝ := signSum J ℓ (fun _ => 1) a

/-- The Ising mean at the amplitudes `a`. -/
def signMean (J : V → V → ℝ) (ℓ : V → ℝ) (f : (V → ℤˣ) → ℝ) (a : V → ℝ) : ℝ :=
  signSum J ℓ f a / mass J ℓ a

/-- The source of the marked paths which end at the field `d`. -/
def fieldSource (J : V → V → ℝ) (ℓ d : V → ℝ) (i : V) (a : V → ℝ) : ℝ := d i * mass J ℓ a

/-- The marked function `P_i^d(a)`. -/
def marked (J : V → V → ℝ) (ℓ d : V → ℝ) (i : V) (a : V → ℝ) : ℝ :=
  flux i (rate J (fieldSource J ℓ d) i) a

omit [Fintype V] [DecidableEq V] in
theorem signed_mem (s : V → ℤˣ) (a : V → ℝ) (i : V) : signed s a i = ((s i : ℤ) : ℝ) * a i := rfl

theorem signSum_eq_average (f : (V → ℝ) → ℝ) (a : V → ℝ) :
    signSum J ℓ (fun s => f (signed s a)) a = average J (fun ξ => f ξ * pull ℓ ξ) a := by
  simp only [signSum, average, pull, Real.exp_add]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

theorem mass_eq_average : mass J ℓ = average J (pull ℓ) := by
  funext a
  rw [mass, signSum_eq_average fun _ => 1]
  simp only [one_mul]

theorem mass_pos (a : V → ℝ) : 0 < mass J ℓ a := by
  refine div_pos (Finset.sum_pos (fun s _ => ?_) Finset.univ_nonempty) (by positivity)
  rw [one_mul]
  exact Real.exp_pos _

theorem contDiff_signSum {n : ℕ∞ω} (f : (V → ℤˣ) → ℝ) : ContDiff ℝ n (signSum J ℓ f) := by
  unfold signSum energy signed
  fun_prop

theorem contDiff_mass {n : ℕ∞ω} : ContDiff ℝ n (mass J ℓ) := contDiff_signSum _

theorem continuous_mass : Continuous (mass J ℓ) := (contDiff_mass (n := 0)).continuous

theorem contDiff_fieldSource {n : ℕ∞ω} (i : V) : ContDiff ℝ n (fieldSource J ℓ d i) :=
  contDiff_const.mul contDiff_mass

theorem continuous_fieldSource (i : V) : Continuous (fieldSource J ℓ d i) :=
  continuous_const.mul continuous_mass

/-- The amplitude times the marked function is the series of open paths. -/
theorem path_eq_marked (i : V) (a : V → ℝ) :
    path J (fieldSource J ℓ d) i a = a i * marked J ℓ d i a := path_eq_flux continuous_fieldSource i a

theorem rate_eq (i : V) (a : V → ℝ) : rate J (fieldSource J ℓ d) i a =
    d i * mass J ℓ a + ∑ j, J i j * (a j * marked J ℓ d j a) := by
  simp only [rate, fieldSource]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (path_eq_marked j a))

/-- The marked functions are smooth in all amplitudes. -/
theorem contDiff_marked (i : V) : ContDiff ℝ ∞ (marked J ℓ d i) :=
  contDiff_infty.mpr fun _ => contDiff_flux i ((contDiff_fieldSource i).add
    (ContDiff.sum fun x _ => contDiff_const.mul (contDiff_path (fun i => contDiff_fieldSource i) x)))

theorem continuous_marked (i : V) : Continuous (marked J ℓ d i) := (contDiff_marked i).continuous

/-- Equation (6), the derivative of a marked function in its own amplitude. -/
theorem hasDerivAt_marked (i : V) (a : V → ℝ) :
    HasDerivAt (fun t => marked J ℓ d i (update a i t))
      (d i * mass J ℓ a + ∑ j, J i j * (a j * marked J ℓ d j a)) (a i) := by
  have h := hasDerivAt_flux i (continuous_rate (J := J) (continuous_fieldSource (J := J) (ℓ := ℓ)
    (d := d)) i) a (a i)
  rwa [update_eq_self, rate_eq] at h

/-- Equation (6), the value at zero amplitude. -/
theorem marked_zero {i : V} {a : V → ℝ} (h : a i = 0) : marked J ℓ d i a = 0 := flux_zero_of i _ h

/-- Equation (5) for a graph without loops. -/
theorem marked_eq (h0 : ∀ i, J i i = 0) (i : V) (a : V → ℝ) : marked J ℓ d i a =
    ∫ s in (0:ℝ)..a i, (d i * mass J ℓ (update a i s) +
      ∑ j, J i j * a j * marked J ℓ d j (update a i s)) := by
  rw [marked, flux]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [rate_eq]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : j = i
  · rw [hj, h0, zero_mul, zero_mul, zero_mul]
  · rw [update_of_ne hj, mul_assoc]

/-- The solution of (6) is unique among continuous functions. -/
theorem marked_unique {P : V → (V → ℝ) → ℝ} (hP : ∀ i, Continuous (P i))
    (h0 : ∀ i a, a i = 0 → P i a = 0)
    (hd : ∀ i a, HasDerivAt (fun t => P i (update a i t))
      (d i * mass J ℓ a + ∑ j, J i j * (a j * P j a)) (a i)) (i : V) :
    P i = marked J ℓ d i := by
  let R (i : V) (a : V → ℝ) : ℝ := d i * mass J ℓ a + ∑ j, J i j * (a j * P j a)
  have cR (i) : Continuous (R i) := (continuous_const.mul continuous_mass).add
    (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).mul (hP j)))
  have h1 (i : V) (a : V → ℝ) : P i a = flux i (R i) a := by
    rw [eq_flux_partial (cR i) i (hd i) a, h0 i _ (update_self i 0 a), zero_add]
  have h2 (i : V) : (fun a => a i * P i a) = path J (fieldSource J ℓ d) i :=
    path_unique (f := fun i a => a i * P i a) continuous_fieldSource
      (fun i => (continuous_apply i).mul (hP i))
        (fun i => funext fun a => congrArg (a i * ·) (h1 i a)) i
  funext a
  rw [h1, marked]
  congr 1
  funext b
  simp only [R, rate, fieldSource]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (congrFun (h2 j) b))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
