module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Magnet

/-! The kernel of the marked paths of the Ising signs and its readings,
continuity/scalar-variance/transport.md, section 1. It is symmetric and
nonnegative, is bounded by the pair function and takes the field to the mean
sign. It does not depend on the signs of the amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function FixedCenter.Large.Wick

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ d e : V → ℝ}

/-- The marked mean `M_i[d]`. -/
def reading (J : V → V → ℝ) (ℓ d a : V → ℝ) (i : V) : ℝ := marked J ℓ d i a / mass J ℓ a

/-- The kernel `K_ij` of the marked paths. -/
def kernel (J : V → V → ℝ) (ℓ a : V → ℝ) (i j : V) : ℝ :=
  a i * marked J ℓ (Pi.single j 1) i a / mass J ℓ a

theorem fieldSource_single (j : V) :
    fieldSource J ℓ (Pi.single j 1) = pin (mass J ℓ) j := by
  funext i a
  by_cases h : i = j <;> simp [fieldSource, pin, h]

theorem kernel_eq_path (a : V → ℝ) (i j : V) :
    kernel J ℓ a i j = path J (pin (mass J ℓ) j) i a / mass J ℓ a := by
  rw [kernel, ← path_eq_marked, fieldSource_single]

theorem continuous_reading (i : V) : Continuous fun a => reading J ℓ d a i :=
  (continuous_marked i).div₀ continuous_mass fun a => (mass_pos a).ne'

theorem continuous_kernel (i j : V) : Continuous fun a => kernel J ℓ a i j :=
  ((continuous_apply i).mul (continuous_marked i)).div₀ continuous_mass fun a => (mass_pos a).ne'

theorem contDiff_reading {n : ℕ} (i : V) : ContDiff ℝ n fun a => reading J ℓ d a i :=
  ((contDiff_marked i).of_le (by exact_mod_cast le_top)).div contDiff_mass
    fun a => (mass_pos a).ne'

theorem kernel_symm (hJ : ∀ x y, J x y = J y x) (a : V → ℝ) (i j : V) :
    kernel J ℓ a i j = kernel J ℓ a j i := by
  rw [kernel_eq_path, kernel_eq_path, path_swap hJ continuous_mass]

theorem pin_nonneg (j i : V) (a : V → ℝ) : 0 ≤ pin (mass J ℓ) j i a := by
  unfold pin
  split_ifs
  exacts [(mass_pos a).le, le_rfl]

theorem kernel_nonneg (hJ : ∀ x y, 0 ≤ J x y) (a : V → ℝ) (i j : V) : 0 ≤ kernel J ℓ a i j := by
  rw [kernel_eq_path]
  exact div_nonneg (path_nonneg hJ (pin_nonneg j) i a) (mass_pos a).le

theorem marked_eq_sum (d : V → ℝ) (i : V) (a : V → ℝ) :
    marked J ℓ d i a = ∑ j, d j * marked J ℓ (Pi.single j 1) i a := by
  have h (S : Finset V) : marked J ℓ (fun x => ∑ j ∈ S, d j * (Pi.single j 1 : V → ℝ) x) i a =
      ∑ j ∈ S, d j * marked J ℓ (Pi.single j 1) i a := by
    induction S using Finset.induction_on with
    | empty => simpa using marked_const_mul (J := J) (ℓ := ℓ) (d := fun _ => 0) 0 i a
    | insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      rw [marked_add, marked_const_mul, ih]
  rw [← h Finset.univ]
  congr 2
  funext x
  simp [Pi.single_apply]

/-- The kernel applied to a field. -/
theorem sum_kernel (d a : V → ℝ) (i : V) :
    ∑ j, kernel J ℓ a i j * d j = a i * reading J ℓ d a i := by
  rw [reading, marked_eq_sum d, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [kernel]; ring

/-- The marked mean of the full field is the mean sign. -/
theorem reading_own (hJ : ∀ x y, J x y = J y x) (a : V → ℝ) (i : V) :
    reading J ℓ ℓ a i = signMean J ℓ (fun s => ((s i : ℤ) : ℝ)) a := by
  rw [reading, marked_own hJ, signMean]

/-- The kernel takes the field to the amplitude times the mean sign. -/
theorem sum_kernel_own (hJ : ∀ x y, J x y = J y x) (a : V → ℝ) (i : V) :
    ∑ j, kernel J ℓ a i j * ℓ j = a i * signMean J ℓ (fun s => ((s i : ℤ) : ℝ)) a := by
  rw [sum_kernel, reading_own hJ]

theorem reading_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hd : ∀ i, 0 ≤ d i) {i : V} {a : V → ℝ}
    (ha : 0 ≤ a i) : 0 ≤ reading J ℓ d a i := div_nonneg (marked_nonneg hJ hd ha) (mass_pos a).le

theorem reading_mono (hJ : ∀ x y, 0 ≤ J x y) (h : ∀ i, d i ≤ e i) {i : V} {a : V → ℝ}
    (ha : 0 ≤ a i) : reading J ℓ d a i ≤ reading J ℓ e a i :=
  div_le_div_of_nonneg_right (marked_mono hJ h ha) (mass_pos a).le

theorem signMean_le_one {f : (V → ℤˣ) → ℝ} (h : ∀ s, f s ≤ 1) (a : V → ℝ) :
    signMean J ℓ f a ≤ 1 := (div_le_one (mass_pos a)).mpr (signSum_mono h a)

theorem unit_le_one (s : ℤˣ) : ((s : ℤ) : ℝ) ≤ 1 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

theorem reading_le_one (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)
    (h : ∀ i, d i ≤ ℓ i) {i : V} {a : V → ℝ} (ha : 0 ≤ a i) : reading J ℓ d a i ≤ 1 := by
  refine (reading_mono hJ h ha).trans ?_
  rw [reading_own hs]
  exact signMean_le_one (fun s => unit_le_one _) a

/-- The pair function has the marked paths and the paths ended at two fields. -/
theorem pair_eq_path (hJ : ∀ x y, J x y = J y x) (i j : V) (a : V → ℝ) :
    a i * a j * signSum J ℓ (fun s => ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ)) a =
      path J (pin (mass J ℓ) j) i a +
        path J (fun x a => ℓ x * path J (fieldSource J ℓ ℓ) j a) i a := by
  have hp : Continuous (pull ℓ) := by unfold pull; fun_prop
  have hx (k : V) : Continuous fun ξ : V → ℝ => ξ k := continuous_apply k
  let X (i : V) : (V → ℝ) → ℝ := average J fun ξ => ξ i * (ξ j * pull ℓ ξ)
  have cX (i) : Continuous (X i) := continuous_average ((hx i).mul ((hx j).mul hp))
  have hy : average J (fun ξ => ξ j * pull ℓ ξ) = path J (fieldSource J ℓ ℓ) j := by
    funext b
    rw [path_eq_marked, marked_own hJ, ← signSum_const_mul, ← signSum_eq_average]
    exact congrArg (signSum J ℓ · b) (funext fun s => mul_comm _ _)
  have cy := continuous_path (J := J) (continuous_fieldSource (J := J) (ℓ := ℓ) (d := ℓ)) j
  have hg (x : V) : Continuous fun a => ℓ x * path J (fieldSource J ℓ ℓ) j a :=
    continuous_const.mul cy
  have hc := continuous_pin (continuous_mass (J := J) (ℓ := ℓ)) j
  have h1 (i : V) : X i = sweep i fun a =>
      (pin (mass J ℓ) j i a + ℓ i * path J (fieldSource J ℓ ℓ) j a) + ∑ x, J i x * X x a := by
    have hd (ξ : V → ℝ) : HasDerivAt (fun t => update ξ i t j * pull ℓ (update ξ i t))
        ((if j = i then 1 else 0) * pull ℓ ξ + ξ j * (pull ℓ ξ * ℓ i)) (ξ i) := by
      have q1 : HasDerivAt (fun t => ∑ k, ℓ k * update ξ i t k)
          (∑ k, ℓ k * (if k = i then 1 else 0)) (ξ i) :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_update_apply ξ i k _).const_mul _
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at q1
      have q2 := (hasDerivAt_update_apply ξ i j (ξ i)).fun_mul q1.exp
      simp only [update_eq_self] at q2
      exact q2
    have h := average_leg (J := J) hJ (f := fun ξ => ξ j * pull ℓ ξ)
      (f' := fun ξ => (if j = i then 1 else 0) * pull ℓ ξ + ξ j * (pull ℓ ξ * ℓ i))
      ((hx j).mul hp) ((continuous_const.mul hp).add ((hx j).mul (hp.mul continuous_const))) i hd
    refine h.trans ?_
    congr 1
    funext b
    rw [average_add, average_add, average_const_mul, ← mass_eq_average]
    congr 1
    · congr 1
      · by_cases hij : i = j
        · simp [pin, hij]
        · simp [pin, hij, Ne.symm hij]
      · rw [← hy, ← average_const_mul]
        congr 1
        funext ξ
        ring
    · simp only [Finset.mul_sum]
      rw [average_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← average_const_mul]
      congr 1
      funext ξ
      ring
  have h2 := path_unique (f := X) (g := fun i a =>
    pin (mass J ℓ) j i a + ℓ i * path J (fieldSource J ℓ ℓ) j a)
      (fun i => (hc i).add (hg i)) cX h1 i
  rw [← path_add hc hg, ← h2, ← signSum_const_mul]
  have h3 := signSum_eq_average (J := J) (ℓ := ℓ) (fun ξ => ξ i * ξ j) a
  simp only [mul_assoc] at h3
  change _ = average J (fun ξ => ξ i * (ξ j * pull ℓ ξ)) a
  rw [← h3]
  congr 1
  funext s
  rw [signed_mem, signed_mem]
  ring

/-- The marked kernel is at most the pair function. -/
theorem kernel_le (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (hℓ : ∀ i, 0 ≤ ℓ i)
    (a : V → ℝ) (i j : V) : kernel J ℓ a i j ≤
      a i * a j * signMean J ℓ (fun s => ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ)) a := by
  have h := pair_eq_path (ℓ := ℓ) hs i j a
  have h1 : 0 ≤ path J (fun x a => ℓ x * path J (fieldSource J ℓ ℓ) j a) i a :=
    path_nonneg hJ (fun x b => mul_nonneg (hℓ x)
      (path_nonneg hJ (fun y c => mul_nonneg (hℓ y) (mass_pos c).le) j b)) i a
  rw [kernel_eq_path, signMean, ← mul_div_assoc, h]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right h1) (mass_pos a).le

/-- The partition function does not depend on the signs of the amplitudes. -/
theorem mass_signed (s : V → ℤˣ) (a : V → ℝ) : mass J ℓ (signed s a) = mass J ℓ a := by
  rw [mass, mass, signSum, signSum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun t => ?_
  have h : signed t (signed s a) = signed (t * s) a := funext fun x => by simp [signed, mul_assoc]
  rw [h]
  rfl

omit [Fintype V] in
theorem sweep_signed (s : V → ℤˣ) (i : V) (f : (V → ℝ) → ℝ) (a : V → ℝ) :
    sweep i f (signed s a) = sweep i (fun a => f (signed s a)) a := by
  simp only [sweep, signed_update]
  change ((s i : ℤ) : ℝ) * a i * ∫ t in (0:ℝ)..((s i : ℤ) : ℝ) * a i, f (update (signed s a) i t) = _
  rcases Int.units_eq_one_or (s i) with h | h
  · simp [h]
  · have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := a i)
      fun t => f (update (signed s a) i t)
    have h3 : ((s i : ℤ) : ℝ) = -1 := by simp [h]
    simp only [h3, neg_one_mul]
    rw [h2, neg_zero, intervalIntegral.integral_symm 0 (-a i)]
    ring

theorem kernel_signed (s : V → ℤˣ) (a : V → ℝ) (i j : V) :
    kernel J ℓ (signed s a) i j = kernel J ℓ a i j := by
  have hc := continuous_pin (continuous_mass (J := J) (ℓ := ℓ)) j
  have h := path_unique (J := J) (g := pin (mass J ℓ) j)
    (f := fun i a => path J (pin (mass J ℓ) j) i (signed s a)) hc
    (fun i => (continuous_path hc i).comp (continuous_signed s)) (fun i => ?_) i
  · rw [kernel_eq_path, kernel_eq_path, mass_signed, congrFun h a]
  · funext b
    have h1 := congrFun (path_eq (J := J) hc i) (signed s b)
    refine h1.trans ((sweep_signed s i _ b).trans ?_)
    congr 1
    funext c
    rw [pin, mass_signed]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
