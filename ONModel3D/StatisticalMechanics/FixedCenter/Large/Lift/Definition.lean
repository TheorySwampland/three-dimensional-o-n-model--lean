module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower

/-! Local bounds at an independent set of sites and the lower bound for the
circle system, uniform-phase-diagram/arm/lift.md, lines 1–27, and
uniform-phase-diagram/arm/diagonal.md, (1). The couplings may differ from
edge to edge, and the bounds are imposed only at the set and its neighbours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open LeeYang PhaseDiagram

/-- Equal sites or the two ends of an edge of nonzero strength. -/
def Near {I E : Type} (u v : E → I) (J : E → ℝ) (i j : I) : Prop :=
  j = i ∨ ∃ e, J e ≠ 0 ∧ ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i))

/-- The edges of nonzero strength at a site. -/
def star {I E : Type} [Fintype E] (u v : E → I) (J : E → ℝ) (i : I) : Finset E := by
  classical exact Finset.univ.filter fun e => J e ≠ 0 ∧ (u e = i ∨ v e = i)

/-- An independent set where degrees, couplings and fields are bounded at every
site and its neighbours, and the nonzero couplings at the set are at least `k`. -/
structure Local {I E : Type} [Fintype E] (u v : E → I) (J : E → ℝ) (h : I → ℝ) (S : Finset I)
    (d : ℕ) (k K : ℝ) : Prop where
  coupling_nonneg : ∀ e, 0 ≤ J e
  field_nonneg : ∀ i, 0 ≤ h i
  independent : ∀ e, J e ≠ 0 → ¬(u e ∈ S ∧ v e ∈ S)
  lower : ∀ e, J e ≠ 0 → (u e ∈ S ∨ v e ∈ S) → k ≤ J e
  degree : ∀ i ∈ S, ∀ j, Near u v J i j → (star u v J j).card ≤ d
  upper : ∀ i ∈ S, ∀ j, Near u v J i j → ∀ e ∈ star u v J j, J e ≤ K
  field : ∀ i ∈ S, ∀ j, Near u v J i j → h j ≤ K

/-- The mean of a function of the angles for couplings along the edges and
fields along the first axis. -/
def circleMean {I E : Type} [Fintype I] [Fintype E] (u v : E → I) (A : E → ℝ) (g : I → ℝ)
    (F : (I → Circle) → ℝ) : ℝ :=
  XY.angleAverage (Plane.charge u v) (Sum.elim A g) 1 F

/-- The lower bound for the circle system, with a constant depending only on the local
bounds. -/
def CircleBound : Prop :=
  ∀ (d : ℕ) (k K : ℝ), 0 < k → ∃ c : ℝ, 0 < c ∧
    ∀ (I E : Type) [Fintype I] [Fintype E] (u v : E → I) (A : E → ℝ) (g : I → ℝ) (S : Finset I),
      Local u v A g S d k K → ∀ x : I → ℝ,
        c * ∑ i ∈ S, circleMean u v A g (fun z => XY.re (z i * z i)) * x i ^ 2 ≤
          (∑ i, x i * circleMean u v A g fun z => XY.re (z i)) ^ 2 -
            ∑ i, ∑ j, x i * x j * circleMean u v A g fun z => XY.re (z i * z j)

/-- The lower bound for the system with `N` components. The matrix is the
transverse two-point function minus the covariance of the coordinate along the
field. -/
def SpinBound (N : ℕ+) : Prop :=
  ∀ (d : ℕ) (k K : ℝ), 0 < k → ∃ c : ℝ, 0 < c ∧
    ∀ (I E : Type) [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ) (h : I → ℝ) (S : Finset I),
      Local u v J h S d k K → ∀ (a b : Fin N), a ≠ b → ∀ x : I → ℝ,
        c * ∑ i ∈ S, mean (Plane.energy a u v J h 0)
            (fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2) * x i ^ 2 ≤
          ∑ i, ∑ j, x i * x j *
            (mean (Plane.energy a u v J h 0) (fun σ => (σ i).val b * (σ j).val b) -
              (mean (Plane.energy a u v J h 0) (fun σ => (σ i).val a * (σ j).val a) -
                mean (Plane.energy a u v J h 0) (fun σ => (σ i).val a) *
                  mean (Plane.energy a u v J h 0) fun σ => (σ j).val a))

variable {I E : Type} [Fintype E] {u v : E → I} {J : E → ℝ} {h : I → ℝ} {S : Finset I}
  {d : ℕ} {k K : ℝ}

omit [Fintype E] in
theorem Near.refl (i : I) : Near u v J i i := Or.inl rfl

theorem mem_star {i : I} {e : E} : e ∈ star u v J i ↔ J e ≠ 0 ∧ (u e = i ∨ v e = i) := by
  simp [star]

/-- The total strength at a site next to the set is bounded. -/
theorem Local.strength (hl : Local u v J h S d k K) (hK : 0 ≤ K) {i j : I} (hi : i ∈ S)
    (hj : Near u v J i j) : ∑ e ∈ star u v J j, J e ≤ d * K := by
  refine (Finset.sum_le_card_nsmul _ _ K fun e he => hl.upper i hi j hj e he).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl.degree i hi j hj)) hK

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
