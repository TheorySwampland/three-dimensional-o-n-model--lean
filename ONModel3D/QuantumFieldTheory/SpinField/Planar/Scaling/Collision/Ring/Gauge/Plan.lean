module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Power

/-! Layer bounds at the price scale. The mesh threshold is read on
the filter of the gauge and can depend on the fixed geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian Replica Filter

structure ProfileAt (Γ : Gauge) (C r : ℝ) (D : Zone) : Prop where
  pos : 0 < r
  width : 0 < D.width
  shape : ∀ y ∈ D.region, 0 ≤ D.shape y ∧ D.shape y * Γ.rate r ≤ C
  size : Γ.rate D.width ≤ C * Γ.rate r

def rightUnitAt (z : UnitFn) (Γ : Gauge) (n : ℕ) (r : ℝ) : ℝ :=
  leftUnit z n * Γ.rate r

structure WithinAt (ν : State) (z : UnitFn) (Γ : Gauge) (M : ℝ) (n : ℕ) (r : ℝ)
    (D : Zone) (t : ℝ) : Prop where
  sign : 0 ≤ D.dose z n t ∨ D.dose z n t ≤ 0
  total : ∑ i ∈ |D.dose z n t|.support, |D.dose z n t| i *
    leftUnit z n * rightUnitAt z Γ n r ≤ M * |t|
  row : ∀ i, |D.dose z n t| i ≠ 0 →
    ∑ x ∈ |D.dose z n t|.support, Free.edge ν i x * |D.dose z n t| x ≤ M * |t|

def CapacityAt (ν : State) (z : UnitFn) (Γ : Gauge) (C M : ℝ) : Prop :=
  0 < M ∧ ∀ {r : ℝ} {D : Zone}, ProfileAt Γ C r D →
    ∀ᶠ n : ℕ in Γ.net, ∀ t : ℝ, WithinAt ν z Γ M n r D t

variable {K : Type}

structure PlanAt [Fintype K] [LinearOrder K] (Γ : Gauge) (C M T η : ℝ) (r : K → ℝ)
    (D : K → Zone) (t : K → ℝ) : Prop where
  profile : ∀ j, ProfileAt Γ C (r j) (D j)
  apart : ∀ j k, j ≠ k → ∀ x ∈ (D j).region, ∀ y ∈ (D k).region, r k / 4 ≤ dist x y
  order : ∀ j k, j < k → Γ.rate (r k) ≤ η * Γ.rate (r j)
  small : ∀ j, cost M t j ≤ 1/8
  bound : ∑ j, cost M t j ≤ T
  leak : 0 ≤ η
  tiny : η * T * Real.exp (8*T) ≤ 1/4

variable {Δ C M T η r : ℝ} {D : Zone} {ν : State} {z : UnitFn} {Γ : Gauge}

theorem Profile.general (h : Profile Δ C r D) : ProfileAt (homogeneous Δ) C r D :=
  ⟨h.pos,h.width,h.shape,h.size⟩

theorem ProfileAt.original (h : ProfileAt (homogeneous Δ) C r D) : Profile Δ C r D :=
  ⟨h.pos,h.width,h.shape,h.size⟩

theorem Capacity.general (h : Capacity ν z Δ C M) : CapacityAt ν z (homogeneous Δ) C M :=
  ⟨h.1,fun hp => (h.2 hp.original).mono fun _ hn t => ⟨(hn t).1,(hn t).2,(hn t).3⟩⟩

theorem CapacityAt.original (h : CapacityAt ν z (homogeneous Δ) C M) : Capacity ν z Δ C M :=
  ⟨h.1,fun hp => (h.2 hp.general).mono fun _ hn t => ⟨(hn t).1,(hn t).2,(hn t).3⟩⟩

theorem Plan.general [Fintype K] [LinearOrder K] {a : K → ℝ} {d : K → Zone} {t : K → ℝ}
    (h : Plan Δ C M T η a d t) : PlanAt (homogeneous Δ) C M T η a d t :=
  ⟨fun i => (h.profile i).general,h.apart,h.order,h.small,h.bound,h.leak,h.tiny⟩

theorem PlanAt.original [Fintype K] [LinearOrder K] {a : K → ℝ} {d : K → Zone} {t : K → ℝ}
    (h : PlanAt (homogeneous Δ) C M T η a d t) : Plan Δ C M T η a d t :=
  ⟨fun i => (h.profile i).original,h.apart,h.order,h.small,h.bound,h.leak,h.tiny⟩

theorem rightUnitAt_pos (z : UnitFn) (Γ : Gauge) (n : ℕ) (hr : 0 < r) :
    0 < rightUnitAt z Γ n r :=
  mul_pos (leftUnit_pos z n) (Γ.pos hr)

theorem Control.edge_quarter (h : Control ν z Γ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ i j : Site,
      r/4 ≤ dist (Harmonic.Spatial.point n i) (Harmonic.Spatial.point n j) →
      Free.edge ν i j ≤ leftUnit z n * rightUnitAt z Γ n r / 4 := by
  filter_upwards [h.edge (by positivity : 0 < r/4)] with n hn i j hij
  have hu := spinUnit_pos z n
  have he : spinUnit z n ^ 2 * (leftUnit z n * rightUnitAt z Γ n r / 4) =
      256 * Γ.rate r := by
    rw [rightUnitAt,leftUnit]
    field_simp
    ring
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hu),he]
  refine (hn i j hij).trans ?_
  linarith only [h.quarter hr,Γ.pos hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
