module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Mixture
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Bound
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Conditional
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Screen
import Mathlib.Tactic

/-! The mean of the path kernel in the field of an observed set,
continuity/predict-ward.md, lines 21–37. The conditional partition functions
cancel, and what is left are the paths of the full graph which avoid the set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function FixedCenter.Large.Wick LayerBridge.Capacity
open LeeYang (prior)
open Markov (spins rest core off avoiding vectors)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {S : Finset V}

omit [DecidableEq V] in
theorem energyOf_eq_spins (J : V → V → ℝ) (h : V → SpinSpace N) : energyOf J h = spins J h := rfl

/-- The comparison of continuity/real-wick.md, (1), for all fields. -/
theorem hasPathBound (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) :
    Markov.HasPathBound N J := fun h u v x y _ => covariance_le (h := h) hJ hJ0 x y u v

/-- The weight of the open paths from `i` to `j` which avoid `S`, continuity/predict-ward.md,
line 19. Paths with an end in `S` do not count. -/
def avoidKernel (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (i j : V) : ℝ :=
  avoiding J (Mark.pin (vacuum J h) j) (S : Set V) i 1 / vacuum J h 1

theorem avoidKernel_nonneg (hJ0 : ∀ x y, 0 ≤ J x y) (i j : V) : 0 ≤ avoidKernel J h S i j := by
  refine div_nonneg ?_ (vacuum_nonneg 1)
  rw [avoiding]
  split_ifs
  exacts [le_rfl, path_nonneg (Markov.off_nonneg hJ0 _) (pin_vacuum_nonneg j) i 1]

theorem avoidKernel_mono (hJ0 : ∀ x y, 0 ≤ J x y) {T : Finset V} (hS : S ⊆ T) (i j : V) :
    avoidKernel J h T i j ≤ avoidKernel J h S i j :=
  div_le_div_of_nonneg_right (hasSum_le (fun n => Markov.miss_anti (continuous_pin_vacuum j) hJ0
    (pin_vacuum_nonneg j) (Finset.coe_subset.mpr hS) n i 1)
      (Markov.hasSum_miss (continuous_pin_vacuum j) (T : Set V) i 1)
        (Markov.hasSum_miss (continuous_pin_vacuum j) (S : Set V) i 1)) (vacuum_nonneg 1)

theorem avoidKernel_empty (i j : V) : avoidKernel J h ∅ i j = openKernel J h i j := by
  rw [avoidKernel, Finset.coe_empty, Markov.avoiding_empty]
  rfl

theorem avoidKernel_le (hJ0 : ∀ x y, 0 ≤ J x y) (i j : V) :
    avoidKernel J h S i j ≤ openKernel J h i j :=
  (avoidKernel_mono hJ0 (Finset.empty_subset S) i j).trans_eq (avoidKernel_empty i j)

/-- No path avoids `S` if `S` separates its ends. The ends may lie in `S`. -/
theorem avoidKernel_eq_zero {W : Set V} {i j : V} (hi : i ∈ W) (hj : j ∉ W ∨ j ∈ S)
    (hW : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → x ∈ S ∨ y ∈ S) : avoidKernel J h S i j = 0 := by
  have hc := continuous_pin_vacuum (J := J) (h := h) j
  rw [avoidKernel, div_eq_zero_iff]
  left
  by_cases hiS : i ∈ (S : Set V)
  · exact Markov.avoiding_of_mem hiS 1
  have h0 (n : ℕ) := Markov.miss_separated (J := J) (U := (S : Set V)) (W := W \ (S : Set V)) hc
    (fun x hx r => by
      have hxj : x ≠ j := by
        rintro rfl
        exact hj.elim (fun h => h hx.1) fun h => hx.2 h
      simp [Mark.pin, hxj])
    (fun x hx y hy hxy => by
      by_cases hyS : y ∈ (S : Set V)
      · exact .inr hyS
      · exact hW x hx.1 y (fun h => hy ⟨h, hyS⟩) hxy) n i ⟨hi, hiS⟩ 1
  exact (Markov.hasSum_miss (J := J) hc (S : Set V) i 1).unique (by simp only [h0]; exact hasSum_zero)

omit [DecidableEq V] in
theorem continuous_action_joint (J : V → V → ℝ) :
    Continuous fun p : (V → SpinSpace N) × (V → SpinSpace N) => action J p.1 p.2 := by
  unfold action
  fun_prop

omit [DecidableEq V] in
/-- The partition function depends continuously on the fields and the amplitudes. -/
theorem continuous_vacuum_joint (J : V → V → ℝ) :
    Continuous fun p : (V → SpinSpace N) × (V → ℝ) => vacuum J p.1 p.2 := by
  have hj : Continuous fun p : ((V → SpinSpace N) × (V → ℝ)) × (V → Spin N) =>
      joined (p.1.2, p.2) :=
    continuous_joined.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hc : Continuous fun p : ((V → SpinSpace N) × (V → ℝ)) × (V → Spin N) =>
      1 * Real.exp (action J p.1.1 (joined (p.1.2, p.2))) :=
    continuous_const.mul ((continuous_action_joint J).comp
      ((continuous_fst.comp continuous_fst).prodMk hj)).rexp
  have h1 := continuous_parametric_integral_of_continuous (μ := prior V N) (s := Set.univ)
    (f := fun (p : (V → SpinSpace N) × (V → ℝ)) (σ : V → Spin N) =>
      1 * Real.exp (action J p.1 (joined (p.2, σ)))) hc isCompact_univ
  rw [Measure.restrict_univ] at h1
  have h2 : Continuous fun p : (V → SpinSpace N) × (V → ℝ) => radius N p.2 :=
    continuous_radius.comp continuous_snd
  simp only [vacuum, shell, total]
  exact h2.mul h1

/-- The mean over the observed spins of the partition function of the other sites, with a
reading of the observed spins. -/
theorem integral_core_shell (hJ : ∀ x y, J x y = J y x) (S : Finset V) {f : (V → SpinSpace N) → ℝ}
    (hf : Continuous f) (hfS : DependsOn f (S : Set V)) {r : V → ℝ} (hr : ∀ x ∈ S, r x = 1) :
    ∫ ξ : V → Spin N, f (vectors ξ) * Real.exp (core J h S (vectors ξ)) *
      vacuum (off J (S : Set V)) (rest J h S (vectors ξ)) r ∂prior V N = shell J h f r := by
  have hj (η ξ : V → Spin N) : joined (r, splice S η ξ) =
      fun x => if x ∈ S then vectors ξ x else joined (r, η) x := by
    funext x
    by_cases hx : x ∈ S
    · simp [joined, splice, hx, hr x hx, vectors]
    · simp [joined, splice, hx]
  have hc : Continuous fun σ : V → Spin N => f (joined (r, σ)) *
      Real.exp (action J h (joined (r, σ))) := by
    have hp : Continuous fun σ : V → Spin N => joined (r, σ) :=
      continuous_joined.comp (continuous_const.prodMk continuous_id)
    exact (hf.comp hp).mul (continuous_action.comp hp).rexp
  have h1 : total J h f r = ∫ ξ : V → Spin N, f (vectors ξ) * Real.exp (core J h S (vectors ξ)) *
      total (off J (S : Set V)) (rest J h S (vectors ξ)) (fun _ => 1) r ∂prior V N := by
    rw [total, Markov.integral_splice S hc]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [total]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have h2 : f (joined (r, splice S η ξ)) = f (vectors ξ) := hfS fun x hx => by
      rw [hj]; exact ite_eq_left (Finset.mem_coe.mp hx)
    simp only [one_mul]
    rw [h2, hj, Markov.action_split hJ, Real.exp_add]
    ring
  rw [shell, h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [vacuum, shell]
  ring

/-- The mean over the observed spins of the partition function of the other sites. -/
theorem integral_core_vacuum (hJ : ∀ x y, J x y = J y x) (S : Finset V) {r : V → ℝ}
    (hr : ∀ x ∈ S, r x = 1) : ∫ ξ : V → Spin N, Real.exp (core J h S (vectors ξ)) *
      vacuum (off J (S : Set V)) (rest J h S (vectors ξ)) r ∂prior V N = vacuum J h r := by
  have h1 := integral_core_shell (h := h) (f := fun _ => 1) hJ S continuous_const (fun _ _ _ => rfl) hr
  simp only [one_mul] at h1
  exact h1

theorem moment_one (hJ : ∀ x y, J x y = J y x) (S : Finset V) (ξ : V → Spin N) :
    Markov.moment J h S (fun _ => 1) ξ = Real.exp (core J h S (vectors ξ)) *
      vacuum (off J (S : Set V)) (rest J h S (vectors ξ)) 1 := by
  rw [vacuum_one, Markov.moment, LeeYang.partition, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [one_mul]
  rw [spins, Markov.action_splice hJ, Real.exp_add]
  rfl

/-- The mean of the path kernel in the field of the observed spins against a reading of
them. The paths avoid the observed set, and end at the source with the reading. -/
theorem integral_mul_openKernel (hJ : ∀ x y, J x y = J y x) {f : (V → SpinSpace N) → ℝ}
    (hf : Continuous f) (hfS : DependsOn f (S : Set V)) {i : V} (hi : i ∉ S) (j : V) :
    ∫ ξ : V → Spin N, f (vectors ξ) * Markov.moment J h S (fun _ => 1) ξ *
      openKernel (off J (S : Set V)) (rest J h S (vectors ξ)) i j ∂prior V N =
        path (off J (S : Set V)) (Mark.pin (shell J h f) j) i 1 := by
  let J' := off J (S : Set V)
  let c (ξ : V → Spin N) : V × Fin N → ℝ := flatten (vectors ξ)
  have hc : Continuous c := by
    refine continuous_pi fun p => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp
      ((continuous_apply p.1).comp Markov.continuous_vectors)
  let g (z : V × Fin N → ℝ) (x : V) (r : V → ℝ) : ℝ := f (gather z) *
    Real.exp (core J h S (gather z)) * Mark.pin (vacuum J' (rest J h S (gather z))) j x r
  have hgat := continuous_gather (V := V) (N := N)
  have hcore : Continuous fun z : V × Fin N → ℝ => f (gather z) * Real.exp (core J h S (gather z)) := by
    have : Continuous (core J h S) := by
      unfold core
      fun_prop
    exact (hf.comp hgat).mul (this.comp hgat).rexp
  have hvac : Continuous fun p : (V × Fin N → ℝ) × (V → ℝ) =>
      vacuum J' (rest J h S (gather p.1)) p.2 :=
    (continuous_vacuum_joint J').comp (f := fun p : (V × Fin N → ℝ) × (V → ℝ) =>
      (rest J h S (gather p.1), p.2))
        ((((Markov.continuous_rest J h S).comp hgat).comp continuous_fst).prodMk continuous_snd)
  have hg (x : V) : Continuous fun p : (V × Fin N → ℝ) × (V → ℝ) => g p.1 x p.2 := by
    refine (hcore.comp continuous_fst).mul ?_
    unfold Mark.pin
    split_ifs
    exacts [hvac, continuous_const]
  have h1 (ξ : V → Spin N) : f (vectors ξ) * Markov.moment J h S (fun _ => 1) ξ *
      openKernel J' (rest J h S (vectors ξ)) i j = path J' (g (c ξ)) i 1 := by
    have h2 : 0 < vacuum J' (rest J h S (vectors ξ)) 1 := vacuum_pos fun _ => one_ne_zero
    have h3 : g (c ξ) = fun x r => f (vectors ξ) * Real.exp (core J h S (vectors ξ)) *
        Mark.pin (vacuum J' (rest J h S (vectors ξ))) j x r := rfl
    rw [h3, Mark.path_const_mul _ (continuous_pin_vacuum j), moment_one hJ, openKernel, openPath]
    field_simp
    exact mul_right_comm _ _ _
  have h4 : path J' (fun x r => ∫ ξ, g (c ξ) x r ∂prior V N) i 1 =
      path J' (Mark.pin (shell J h f) j) i 1 := by
    refine path_congr_off (S := (S : Set V)) (fun x _ r hr => ?_) (by simpa using hi) fun _ _ => rfl
    by_cases hx : x = j
    · simp only [g, Mark.pin, hx, ite_true]
      exact integral_core_shell hJ S hf hfS hr
    · simp [g, Mark.pin, hx]
  simp only [J'] at h1
  simp only [h1]
  rw [path_average (prior V N) hc hg, h4]

/-- The mean of the path kernel in the field of the observed spins. The kernel is
taken in the graph without the observed set, continuity/predict-ward.md, lines 30–36. -/
theorem integral_openKernel (hJ : ∀ x y, J x y = J y x) {i : V} (hi : i ∉ S) (j : V) :
    ∫ ξ : V → Spin N, Markov.moment J h S (fun _ => 1) ξ *
      openKernel (off J (S : Set V)) (rest J h S (vectors ξ)) i j ∂prior V N =
        vacuum J h 1 * avoidKernel J h S i j := by
  have hZ : vacuum J h 1 ≠ 0 := (vacuum_pos fun _ => one_ne_zero).ne'
  have h1 := integral_mul_openKernel (h := h) (f := fun _ => 1) hJ continuous_const
    (fun _ _ _ => rfl) hi j
  simp only [one_mul] at h1
  rw [h1, avoidKernel, mul_div_cancel₀ _ hZ, avoiding, ite_eq_right (by simpa using hi)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
