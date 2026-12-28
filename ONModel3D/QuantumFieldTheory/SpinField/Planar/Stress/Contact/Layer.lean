module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Radius

/-! A bound for each active magnetic leg controls the full signed lattice
tail. The physical radius is set after choosing the stencil schedule.
It uses the larger of the two supports and still tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open ContactGrid (lattice lattice_sub)

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {f : Fin n → SpinTest 2}
    {A : Point 2 → Tensor}

/-- Refining the center exclusion, or removing it at the last step,
is the sum of the signed one-leg differences. -/
theorem ContactGrid.lattice_leg_sum (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (k : ℕ) (W : Part → Width) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (j : ℕ) (bottom : Bool) :
    ∑ i : Fin n, lattice ν Δ B z D b k W f A (legMask j bottom i) =
      lattice ν Δ B z D b k W f A (if bottom then fun _ => 1 else centerMask n (j+1)) -
      lattice ν Δ B z D b k W f A (centerMask n j) := by
  let F (m : ℕ) := lattice ν Δ B z D b k W f A (stagedMask n j bottom m)
  simp only [legMask_sub, lattice_sub ν Δ B z D b k W hf hA]
  rw [Fin.sum_univ_eq_sum_range (fun m => F (m+1) - F m), Finset.sum_range_sub F]
  simp only [F, stagedMask_top, stagedMask_zero]

/-- A physical scale at which the inner edge of the shell is either outside
the stopping radius or is to be merged into the last ball. -/
def AtLayer (ρ : ℝ) (j : ℕ) (bottom : Bool) : Prop :=
  ρ ≤ shellSize j ∧ (if bottom then shellSize (j+1) < ρ else ρ ≤ shellSize (j+1))

theorem ContactGrid.lattice_shell_bound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (k : ℕ) (W : Part → Width) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    {ρ C ξ : ℝ}
    (h : ∀ j bottom, AtLayer ρ j bottom → ∀ i : Fin n,
      |lattice ν Δ B z D b k W f A (legMask j bottom i)| ≤ C * shellSize j ^ ξ) :
    ShellBound (fun j => lattice ν Δ B z D b k W f A (fun v => 1 - centerMask n j v))
      ρ (n * C) ξ := by
  intro j hj
  have hsum (bottom : Bool) (hh : AtLayer ρ j bottom) :
      |lattice ν Δ B z D b k W f A (if bottom then fun _ => 1 else centerMask n (j+1)) -
        lattice ν Δ B z D b k W f A (centerMask n j)| ≤ n * C * shellSize j ^ ξ := by
    rw [← lattice_leg_sum ν Δ B z D b k W hf hA j bottom, mul_assoc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h j bottom hh i))
  dsimp only
  constructor
  · intro hh
    rw [lattice_sub ν Δ B z D b k W hf hA (fun _ => 1),
      lattice_sub ν Δ B z D b k W hf hA (fun _ => 1), sub_sub_sub_cancel_left, abs_sub_comm]
    exact hsum false ⟨hj, hh⟩
  · intro hh
    rw [lattice_sub ν Δ B z D b k W hf hA (fun _ => 1)]
    exact hsum true ⟨hj, hh⟩

/-- Cut down to a fixed multiple of the actual stencil support. -/
def stopRadius (L : ℝ) (b : Spacing) (D : Calibration) (k : ℕ) (W : Part → Width) : ℝ :=
  L * (b.val * (tensorRadius D k W : ℝ))

theorem latticeTail_of_legs (ha : Vanishing a) (hw : ∀ c, Fits D a (W c))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    {L C ξ : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hξ : 0 < ξ)
    (h : ∀ᶠ k in atTop, ∀ j bottom, AtLayer (stopRadius L (a k) D k W) j bottom →
      ∀ i : Fin n, |lattice ν Δ B z D (a k) k W f A (legMask j bottom i)| ≤
        C * shellSize j ^ ξ) :
    LatticeTail ν Δ B z D a W f A (centerMask n) := by
  have hr : Tendsto (fun k => stopRadius L (a k) D k W) atTop (𝓝 0) := by
    simpa only [stopRadius, mul_zero] using (tendsto_tensorRadius ha hw).const_mul L
  have hp (k : ℕ) : 0 < stopRadius L (a k) D k W :=
    mul_pos hL (mul_pos (a k).property (Nat.cast_pos.mpr (tensorRadius_pos _ _ _)))
  exact small_shell_tail hr (Eventually.of_forall hp) (mul_nonneg (Nat.cast_nonneg n) hC) hξ
    (h.mono fun k hk => ContactGrid.lattice_shell_bound ν Δ B z D (a k) k W hf hA hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
