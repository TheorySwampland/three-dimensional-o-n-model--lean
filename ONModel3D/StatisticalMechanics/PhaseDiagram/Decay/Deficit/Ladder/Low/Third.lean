module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Absorb
import Mathlib.Algebra.Order.Star.Real

/-! The change of the frozen third cumulants of one path, with one slot restricted, and
the square function of the second cumulants in terms of this change. slow/triangle.md (3), (4),
positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}
  {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ} {γ : Fin K → ℝ}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ} {s : V → ℕ}

omit [Fintype V] [DecidableEq V] in
theorem frozenThree_swap (hF : F.Symmetric) (s : V → ℕ) (x y z : V) :
    F.frozenThree s x (y,z) = F.frozenThree s y (x,z) := by
  simp only [Flow.frozenThree, of_apply]
  rw [show min (s x) (min (s y) (s z)) = min (s y) (min (s x) (s z)) by omega, hF.swap]

omit [Fintype V] [DecidableEq V] in
theorem frozenThree_last (hF : F.Symmetric) (s : V → ℕ) (x y z : V) :
    F.frozenThree s x (y,z) = F.frozenThree s x (z,y) := by
  simp only [Flow.frozenThree, of_apply]
  rw [min_comm (s y) (s z), hF.last]

/-- The norm of the initial third cumulants with one restricted slot, alone or among the others. -/
def startThree (F : Flow V K) (I : V → Prop) : ℝ :=
  norm 4 (keep (fun x _ => I x) (initThree F)) + norm 4 (keep (fun _ c => I c.1) (initThree F))

theorem startThree_nonneg (I : V → Prop) : 0 ≤ startThree F I :=
  add_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _)

/-- The frozen third cumulants with a restricted slot among the others. -/
theorem root_three_le (hF : F.Symmetric) (start : V → Fin m → ℕ) (I : V → Prop) :
    root (fun u => norm 4 (keep (fun _ c => I c.1) (F.frozenThree fun x => start x u))) ≤
      gapThree F start I + startThree F I := by
  refine root_le (fun u => norm_nonneg 4 _) (startThree_nonneg I) fun u => ?_
  have h := Schatten.norm_add_le (p := 4) (by norm_num) (keep (fun _ c => I c.1)
    (F.frozenThree (fun x => start x u) - initThree F)) (keep (fun _ c => I c.1) (initThree F))
  rw [← keep_add, sub_add_cancel] at h
  have h1 : norm 2 (keep (fun _ c => I c.1) (F.frozenThree (fun x => start x u) - initThree F)) =
      norm 2 (keep (fun x _ => I x) (F.frozenThree (fun x => start x u) - initThree F)) := by
    rw [← norm_two_swap]
    congr 1
    refine Matrix.ext fun x p => ?_
    simp only [keep, of_apply, Matrix.sub_apply, initThree]
    rw [frozenThree_swap hF _ p.1 x p.2, hF.swap]
  have h2 := norm_four_le_two (keep (fun _ c => I c.1)
    (F.frozenThree (fun x => start x u) - initThree F))
  rw [h1] at h2
  rw [startThree]
  linarith [norm_nonneg 4 (keep (fun x _ => I x) (initThree F))]

/-- The frozen third cumulants with the single slot restricted. -/
theorem root_three_single_le (F : Flow V K) (start : V → Fin m → ℕ) (I : V → Prop) :
    root (fun u => norm 4 (keep (fun x _ => I x) (F.frozenThree fun x => start x u))) ≤
      gapThree F start I + startThree F I := by
  refine root_le (fun u => norm_nonneg 4 _) (startThree_nonneg I) fun u => ?_
  have h := Schatten.norm_add_le (p := 4) (by norm_num) (keep (fun x _ => I x)
    (F.frozenThree (fun x => start x u) - initThree F)) (keep (fun x _ => I x) (initThree F))
  rw [← keep_add, sub_add_cancel] at h
  have h2 := norm_four_le_two (keep (fun x _ => I x)
    (F.frozenThree (fun x => start x u) - initThree F))
  rw [startThree]
  linarith [norm_nonneg 4 (keep (fun _ c => I c.1) (initThree F))]

/-- The rows of the second replies at the ends of any phase. -/
theorem rowTwo_phase (h : Observed F step start γ δ₁ δ₂ l N) (hF : F.Symmetric) (I : V → Prop)
    (t : Fin m) : norm 4 (keep (fun _ c => I c.1) (F.rowTwo fun x => start x t)) ≤
      √2 * √l * (gapThree F start I + startThree F I) + errTwo F m δ₂ l N I := by
  have h1 := rowTwo_le (s := fun x => start x t) h (fun x u y h1 => h.sweep.order x u y t h1)
    fun c => I c.1
  rw [phaseMean_root h.nonneg, ← mul_assoc] at h1
  have h2 := mul_le_mul_of_nonneg_left (root_three_le hF start I)
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l))
  have h3 : norm 2 (keep (fun (k : Fin K) (c : V × V) => I c.1 ∧
      k.val < min (start c.1 t) (start c.2 t) ∧ k.val < F.τ) (Matrix.of fun k c => δ₂ k c.1 c.2)) ≤
      norm 2 (keep (fun (k : Fin K) (c : V × V) => I c.1 ∧ k.val < F.τ)
        (Matrix.of fun k c => δ₂ k c.1 c.2)) :=
    norm_two_le fun k c => by
      simp only [keep, of_apply]
      by_cases h4 : I c.1 <;> by_cases h5 : k.val < min (start c.1 t) (start c.2 t) <;>
        by_cases h6 : k.val < F.τ <;> simp [h4, h5, h6]
  rw [errTwo]
  linarith

/-- The square norm of the change of the third cumulants at the ends of one phase. -/
theorem three_sub_le (F : Flow V K) (s : V → ℕ) (I : V → Prop) :
    norm 2 (keep (fun x _ => I x) (F.frozenThree s - initThree F)) ≤
      norm 2 (keep (fun x _ => I x) (F.noiseThree s)) +
        (norm 4 (keep (fun _ x => I x) (F.rowOne s)) * norm 4 (F.rowTwo s) +
          2 * (norm 4 (F.rowOne s) * norm 4 (keep (fun _ c => I c.1) (F.rowTwo s))) +
            2 * (norm 4 (keep (fun _ x => I x) (F.rowOne s)) * norm 4 (F.rowOne s) ^ 2)) := by
  let A := (F.rowOne s)ᵀ * F.rowTwo s
  let P : V → V × V → Prop := fun x _ => I x
  let A₂ : Matrix V (V × V) ℝ := Matrix.of fun x p => keep (fun _ c => I c.1) A p.1 (x,p.2)
  let A₃ : Matrix V (V × V) ℝ := Matrix.of fun x p => keep (fun _ c => I c.1) A p.2 (x,p.1)
  have h1 : keep P (F.frozenThree s - initThree F) = keep P (F.noiseThree s) -
      (keep P A + A₂ + A₃) + (2:ℝ) • keep P (F.cube s) := by
    refine Matrix.ext fun x p => ?_
    obtain ⟨y,z⟩ := p
    simp only [keep, P, A₂, A₃, of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, initThree]
    split_ifs
    · rw [F.frozenThree_apply]; ring
    · ring
  have h2 : norm 2 (keep P A) ≤ norm 4 (keep (fun _ x => I x) (F.rowOne s)) *
      norm 4 (F.rowTwo s) := by
    have h3 := contraction_le F s I fun _ => True
    have h4 : keep (fun _ _ => True) (F.rowTwo s) = F.rowTwo s := by
      refine Matrix.ext fun x p => ?_
      simp only [keep, of_apply, ite_true]
    have h5 : keep (fun x _ => I x ∧ True) ((F.rowOne s)ᵀ * F.rowTwo s) = keep P A := by
      simp only [and_true]; rfl
    rwa [h4, h5] at h3
  have h6 : norm 2 (keep (fun _ c => I c.1) A) ≤ norm 4 (F.rowOne s) *
      norm 4 (keep (fun _ c => I c.1) (F.rowTwo s)) := by
    have h3 := contraction_le F s (fun _ => True) fun c => I c.1
    have h4 : keep (fun _ _ => True) (F.rowOne s) = F.rowOne s := by
      refine Matrix.ext fun x p => ?_
      simp only [keep, of_apply, ite_true]
    have h5 : keep (fun _ c => True ∧ I c.1) ((F.rowOne s)ᵀ * F.rowTwo s) =
        keep (fun _ c => I c.1) A := by
      simp only [true_and]; rfl
    rwa [h4, h5] at h3
  have h7 : norm 2 A₂ = norm 2 (keep (fun _ c => I c.1) A) := norm_two_swap _
  have h8 : norm 2 A₃ = norm 2 (keep (fun _ c => I c.1) A) := norm_two_cycle _
  have h9 := cube_le F s I
  have t0 : (1:ℝ) < 2 := by norm_num
  have t1 := Schatten.norm_add_le t0 (keep P (F.noiseThree s) - (keep P A + A₂ + A₃))
    ((2:ℝ) • keep P (F.cube s))
  have t2 := Schatten.norm_sub_le t0 (keep P (F.noiseThree s)) (keep P A + A₂ + A₃)
  have t3 := Schatten.norm_add_le t0 (keep P A + A₂) A₃
  have t4 := Schatten.norm_add_le t0 (keep P A) A₂
  have t5 := Schatten.norm_smul (p := 2) (by norm_num) 2 (keep P (F.cube s))
  rw [abs_two] at t5
  change norm 2 (keep P (F.frozenThree s - initThree F)) ≤ norm 2 (keep P (F.noiseThree s)) + _
  rw [h1]
  change norm 2 (keep P (F.cube s)) ≤ _ at h9
  linarith

/-- The change of the third cumulants. -/
theorem gapThree_le (h : Observed F step start γ δ₁ δ₂ l N) (hF : F.Symmetric) (I : V → Prop)
    {ε ε₃ : ℝ} (hε : 0 ≤ ε) (hε₃ : 0 ≤ ε₃) (hrow : ∀ t, norm 4 (F.rowOne fun x => start x t) ≤ ε)
    (hrow₂ : ∀ t, norm 4 (F.rowTwo fun x => start x t) ≤ ε₃) (hs : √2 * √l * ε ≤ 1/4) :
    gapThree F start I ≤ 2 * root (fun u => norm 2 (keep (fun x _ => I x)
      (F.noiseThree fun x => start x u))) + 2 * ((√2 * √l * (gapTwo F start I +
        norm 4 (keep (fun _ y => I y) (Matrix.of (F.two 0)))) + errOne F m δ₁ l N I) *
          (ε₃ + 2 * ε^2) + 2 * ε * (√2 * √l * startThree F I + errTwo F m δ₂ l N I)) := by
  set ρ := √2 * √l * (gapTwo F start I +
    norm 4 (keep (fun _ y => I y) (Matrix.of (F.two 0)))) + errOne F m δ₁ l N I
  have hl := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  have hg : 0 ≤ gapThree F start I := root_nonneg _
  have hρ : 0 ≤ ρ := add_nonneg (mul_nonneg hl (add_nonneg (root_nonneg _) (norm_nonneg 4 _)))
    (errOne_nonneg I)
  have h0 := startThree_nonneg (F := F) I
  have he := errTwo_nonneg (F := F) (m := m) (δ₂ := δ₂) (l := l) (N := N) I
  have h1 : gapThree F start I ≤ root (fun u => norm 2 (keep (fun x _ => I x)
      (F.noiseThree fun x => start x u))) + (ρ * (ε₃ + 2 * ε^2) + 2 * ε * (√2 * √l *
        (gapThree F start I + startThree F I) + errTwo F m δ₂ l N I)) := by
    refine root_le (fun u => norm_nonneg 2 _) (by positivity) fun u => ?_
    refine (three_sub_le F (fun x => start x u) I).trans (add_le_add le_rfl ?_)
    have h2 := rowOne_phase h I u
    have h3 := rowTwo_phase h hF I u
    have h4 := mul_le_mul h2 (hrow₂ u) (norm_nonneg 4 _) hρ
    have h5 := mul_le_mul (hrow u) h3 (norm_nonneg 4 _) hε
    have h6 := mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg 4 _) (hrow u) 2)
      (sq_nonneg _) hρ
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hs hg]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
