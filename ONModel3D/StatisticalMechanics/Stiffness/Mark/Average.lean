module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Fold

/-! The mean of the marked kernel over the full Gibbs measure is the kernel of the
open paths of the graph for every unit axis, and the two-point function of any
unit axis which is orthogonal to all fields,
continuity/scalar-variance/transport.md, section 3 and (1). All of them solve
the same integral equation in the radii of the spheres, since the marked
functions satisfy (6) and the flux through a sphere is the integral of the
derivative over the smaller spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory
open LeeYang (prior mean partition)
open FixedCenter.Large.Response (scale slope continuous_scale)
open FixedCenter.Large.Wick (signed path)
open scoped InnerProductSpace ContDiff

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {p y : SpinSpace N}

/-- Two readings on the second axis, before the integration. -/
def pairWeight (J : V → V → ℝ) (H : V → SpinSpace N) (y : SpinSpace N) (j : V)
    (x : V → SpinSpace N) : ℝ := along y x j * Real.exp (action J H x)

theorem slope_pairWeight (hJ : ∀ x y, J x y = J y x) (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0)
    (j i : V) (x : V → SpinSpace N) : slope (pairWeight J H y j) x i y =
      (if i = j then Real.exp (action J H x) else 0) +
        ∑ k, J i k * (⟪y, x k⟫_ℝ * pairWeight J H y j x) := by
  have hc : ContDiff ℝ 1 (pairWeight J H y j) :=
    (contDiff_pi.mp (contDiff_along y) j).mul (contDiff_action J H).exp
  refine slope_of_shift hc ?_
  have h1 := (hasDerivAt_action (H := H) hJ hy x i).exp
  have h0 : along y H i = 0 := (real_inner_comm _ _).trans (hH i)
  have h2 : HasDerivAt (fun s => along y (shift x i y s) j) (if i = j then 1 else 0) 0 := by
    simp only [along_shift hy]
    by_cases h : i = j
    · subst h
      simpa using (hasDerivAt_id' (0:ℝ)).const_add (along y x i)
    · simpa [h, Ne.symm h] using hasDerivAt_const (0:ℝ) (along y x j)
  refine (h2.fun_mul h1).congr_deriv ?_
  simp only [shift_zero, h0, add_zero, ite_mul, one_mul, zero_mul]
  refine congrArg _ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [pairWeight, along]; ring

/-- The marked function of the first axis with the weight of the other components. -/
def markWeight (J : V → V → ℝ) (H : V → SpinSpace N) (p : SpinSpace N) (j i : V)
    (x : V → SpinSpace N) : ℝ :=
  marked J (along p H) (Pi.single j 1) i (along p x) * rest J H p x

theorem contDiff_markWeight (j i : V) : ContDiff ℝ 1 (markWeight J H p j i) :=
  (((contDiff_marked i).of_le (by exact_mod_cast le_top)).comp (contDiff_along p)).mul contDiff_rest

theorem slope_markWeight (hp : ‖p‖ = 1) (j i : V) (x : V → SpinSpace N) :
    slope (markWeight J H p j i) x i p = (if i = j then folded J H p x else 0) +
      ∑ k, J i k * (⟪p, x k⟫_ℝ * markWeight J H p j k x) := by
  refine slope_of_shift (contDiff_markWeight j i) ?_
  let a := along p x
  have h1 := hasDerivAt_marked (J := J) (ℓ := along p H) (d := Pi.single j 1) i a
  have h2 : HasDerivAt (fun s : ℝ => a i + s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add (a i)
  rw [← add_zero (a i)] at h1
  have h3 := (h1.comp (0:ℝ) h2).mul_const (rest J H p x)
  have h4 : (fun s => markWeight J H p j i (shift x i p s)) =
      fun s => marked J (along p H) (Pi.single j 1) i (update a i (a i + s)) * rest J H p x :=
    funext fun s => by simp only [markWeight, along_shift hp, rest, drop_shift hp, a]
  rw [h4]
  refine h3.congr_deriv ?_
  rw [mul_one, add_mul, Finset.sum_mul]
  congr 1
  · by_cases h : i = j <;> simp [h, folded, a]
  · exact Finset.sum_congr rfl fun k _ => by simp only [markWeight, along, a]; ring

/-- The unnormalized series of open paths of the graph. At each visit the radius
of the current sphere decreases, and the full weight is read at the last radii. -/
def openWeight (J : V → V → ℝ) (H : V → SpinSpace N) (j i : V) : (V → ℝ) → ℝ :=
  path J (fun i => shellMean fun x => if i = j then Real.exp (action J H x) else 0) i

/-- The mean kernel of the marked open paths of the graph. -/
def openKernel (J : V → V → ℝ) (H : V → SpinSpace N) (i j : V) : ℝ :=
  openWeight J H j i 1 / partition (spinAction J H)

omit [Fintype V] in
theorem continuous_at_site {φ : (V → SpinSpace N) → ℝ} (hφ : Continuous φ) (j i : V) :
    Continuous fun x => if i = j then φ x else 0 := by
  split_ifs
  exacts [hφ, continuous_const]

/-- The marked functions of any unit axis have the open paths as integral. -/
theorem integral_markWeight (hN : 2 ≤ N.val) (hp : ‖p‖ = 1) (i j : V) :
    ∫ σ, along p (vectors σ) i * markWeight J H p j i (vectors σ) ∂prior V N =
      openWeight J H j i 1 := by
  have h1 := shellMean_eq_path hN (J := J) p (g := fun i => markWeight J H p j i)
    (f := fun i x => if i = j then folded J H p x else 0) (fun i => contDiff_markWeight j i)
    (continuous_at_site continuous_folded j) (fun i x => slope_markWeight hp j i x) i
  have h3 : (fun i => shellMean fun x : V → SpinSpace N => if i = j then folded J H p x else 0) =
      fun i => shellMean fun x => if i = j then Real.exp (action J H x) else 0 := by
    funext i r
    by_cases h : i = j
    · have := integral_folded (J := J) (H := H) hp (G := fun _ => 1) continuous_const r
        fun _ _ => rfl
      simp only [one_mul] at this
      simp only [shellMean, h, ite_true, this]
    · simp only [shellMean, h, ite_false]
  rw [h3] at h1
  exact (shellMean_one _).symm.trans (congrFun h1 1)

/-- The pair function of a unit axis without field has the same open paths. -/
theorem integral_pairWeight (hN : 2 ≤ N.val) (hJ : ∀ x y, J x y = J y x)
    (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0) (i j : V) :
    ∫ σ, along y (vectors σ) i * along y (vectors σ) j * Real.exp (spinAction J H σ) ∂prior V N =
      openWeight J H j i 1 := by
  have h2 := shellMean_eq_path hN (J := J) y (g := fun _ => pairWeight J H y j)
    (f := fun i x => if i = j then Real.exp (action J H x) else 0)
    (fun _ => (contDiff_pi.mp (contDiff_along y) j).mul (contDiff_action J H).exp)
    (continuous_at_site continuous_action.rexp j) (fun i x => slope_pairWeight hJ hy hH j i x) i
  refine Eq.trans ?_ ((shellMean_one _).symm.trans (congrFun h2 1))
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  change _ = along y (vectors σ) i * (along y (vectors σ) j * Real.exp (action J H (vectors σ)))
  rw [← mul_assoc]
  rfl

/-- The marked kernel of the coordinates of a configuration on the first axis. -/
def axisKernel (J : V → V → ℝ) (H : V → SpinSpace N) (p : SpinSpace N) (i j : V)
    (σ : V → Spin N) : ℝ := kernel J (along p H) (along p (vectors σ)) i j

theorem continuous_axisKernel (i j : V) : Continuous (axisKernel (N := N) J H p i j) :=
  (continuous_kernel i j).comp ((continuous_along p).comp continuous_vectors)

/-- The last equality in (1). The mean of the marked kernel is the same kernel of
open paths for every unit axis, with arbitrary fields. -/
theorem mean_axisKernel_open (hN : 2 ≤ N.val) (hp : ‖p‖ = 1) (i j : V) :
    mean (spinAction J H) (axisKernel J H p i j) = openKernel J H i j := by
  rw [mean, openKernel, ← integral_markWeight hN hp i j]
  congr 1
  have ho (σ : V → Spin N) : scale 1 σ = vectors σ := funext fun i => by simp [scale, vectors]
  let G (x : V → SpinSpace N) : ℝ := kernel J (along p H) (along p x) i j
  have h := integral_folded (J := J) (H := H) hp (G := G)
    ((continuous_kernel i j).comp (continuous_along p)) 1 fun s σ => by
      simp only [G, ho, along_mirror hp, kernel_signed]
  simp only [ho] at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_))
  have hm := (mass_pos (J := J) (ℓ := along p H) (along p (vectors σ))).ne'
  simp only [G, kernel, folded, markWeight]
  field_simp

/-- The kernel of open paths is the two-point function of a unit axis orthogonal
to all fields. -/
theorem openKernel_eq (hN : 2 ≤ N.val) (hJ : ∀ x y, J x y = J y x)
    (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0) (i j : V) : openKernel J H i j =
      mean (spinAction J H) fun σ => along y (vectors σ) i * along y (vectors σ) j := by
  rw [mean, openKernel, ← integral_pairWeight hN hJ hy hH i j]

/-- The mean of the marked kernel is the two-point function of any unit axis
orthogonal to all fields. The first axis is an arbitrary unit vector. -/
theorem mean_axisKernel (hN : 2 ≤ N.val) (hJ : ∀ x y, J x y = J y x) (hp : ‖p‖ = 1)
    (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0) (i j : V) :
    mean (spinAction J H) (axisKernel J H p i j) =
      mean (spinAction J H) fun σ => along y (vectors σ) i * along y (vectors σ) j :=
  (mean_axisKernel_open hN hp i j).trans (openKernel_eq hN hJ hy hH i j)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
