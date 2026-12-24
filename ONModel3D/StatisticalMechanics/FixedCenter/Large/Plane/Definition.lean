module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.TransversePositive

/-! The two coordinates in a hidden plane, conditioned on all other
coordinates, uniform-phase-diagram/arm/rotation.md, lines 32–40, and
center-kernel/projection.md, lines 22–30. The remaining angles form a circle
system whose couplings contain the radii, with a real field along the first
axis of the plane. Every reading is a function of the whole configuration
that does not change when the angles in the plane are replaced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {I E : Type} {N : ℕ+} {a b : Fin N}

/-- The length of the projection to the plane of `a` and `b`. -/
def radius (a b : Fin N) (s : Spin N) : ℝ := discRadius (spinProj a b s)

theorem continuous_radius (a b : Fin N) : Continuous (radius a b) :=
  (continuous_discRadius a b).comp (continuous_spinProj a b)

theorem radius_nonneg (s : Spin N) : 0 ≤ radius a b s := discRadius_nonneg _

theorem radius_le_one (s : Spin N) : radius a b s ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  linarith only [sq_nonneg ‖(spinProj a b s).val‖]

theorem radius_sq (hab : a ≠ b) (s : Spin N) :
    radius a b s ^ 2 = (s.val a)^2 + (s.val b)^2 := by
  rw [radius, discRadius_sq, ← norm_coord_sq hab, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [coord, sq]

/-- Replace the angles in the plane and keep the other coordinates. -/
def place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) : I → Spin N :=
  fun i => joinSpin hab (spinProj a b (σ i), x i)

theorem continuous_place (hab : a ≠ b) :
    Continuous (fun p : (I → Spin N) × (I → Circle) => place hab p.1 p.2) :=
  continuous_pi fun i => (continuous_joinSpin hab).comp
    (((continuous_spinProj a b).comp ((continuous_apply i).comp continuous_fst)).prodMk
      ((continuous_apply i).comp continuous_snd))

@[simp] theorem spinProj_place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i : I) :
    spinProj a b (place hab σ x i) = spinProj a b (σ i) := spinProj_joinSpin _ _ _

@[simp] theorem radius_place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i : I) :
    radius a b (place hab σ x i) = radius a b (σ i) := by
  rw [radius, spinProj_place, radius]

@[simp] theorem place_place (hab : a ≠ b) (σ : I → Spin N) (x y : I → Circle) :
    place hab (place hab σ x) y = place hab σ y := by
  funext i
  simp only [place, spinProj_joinSpin]

theorem place_first (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i : I) :
    (place hab σ x i).val a = radius a b (σ i) * XY.re (x i) := re_joinSpin hab _ _

theorem place_second (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i : I) :
    (place hab σ x i).val b = radius a b (σ i) * XY.im (x i) := by
  have h := congrArg Complex.im (coord_joinSpin hab (spinProj a b (σ i)) (x i))
  rw [Complex.im_ofReal_mul] at h
  refine Eq.trans ?_ h
  simp [coord, place]

theorem place_other (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i : I)
    (k : Fin N) (ha : k ≠ a) (hb : k ≠ b) : (place hab σ x i).val k = (σ i).val k :=
  joinSpin_other hab _ _ k ha hb

/-- A function of the coordinates outside the plane. -/
def Visible (hab : a ≠ b) (U : (I → Spin N) → ℝ) : Prop :=
  ∀ (σ : I → Spin N) (x : I → Circle), U (place hab σ x) = U σ

/-- The angle differences across the edges followed by the angles at the sites. -/
def charge (u v : E → I) : E ⊕ I → XY.Charge I :=
  Sum.elim (fun e => XY.evaluation (u e) / XY.evaluation (v e)) XY.evaluation

@[simp] theorem charge_edge (u v : E → I) (e : E) (x : I → Circle) :
    charge u v (.inl e) x = x (u e) / x (v e) := rfl

@[simp] theorem charge_site (u v : E → I) (i : I) (x : I → Circle) :
    charge u v (.inr i) x = x i := rfl

variable (a b) (u v : E → I) (J : E → ℝ) (h : I → ℝ)

/-- The couplings of the angles for fixed coordinates outside the plane. -/
def coupling (σ : I → Spin N) : E ⊕ I → ℝ :=
  Sum.elim (fun e => J e * (radius a b (σ (u e)) * radius a b (σ (v e))))
    (fun i => h i * radius a b (σ i))

variable {a b J h} in
theorem coupling_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (k : E ⊕ I) :
    0 ≤ coupling a b u v J h σ k := by
  cases k with
  | inl e => exact mul_nonneg (hJ e) (mul_nonneg (radius_nonneg _) (radius_nonneg _))
  | inr i => exact mul_nonneg (hh i) (radius_nonneg _)

theorem coupling_place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) :
    coupling a b u v J h (place hab σ x) = coupling a b u v J h σ := by
  funext k
  cases k <;> simp [coupling]

theorem continuous_coupling (k : E ⊕ I) :
    Continuous (fun σ : I → Spin N => coupling a b u v J h σ k) := by
  have hr (i : I) : Continuous (fun σ : I → Spin N => radius a b (σ i)) :=
    (continuous_radius a b).comp (continuous_apply i)
  cases k with
  | inl e => exact continuous_const.mul ((hr _).mul (hr _))
  | inr i => exact continuous_const.mul (hr i)

variable [Fintype I] [Fintype E]

/-- The conditional expectation of a function of the angles in the plane. -/
def bracket (σ : I → Spin N) (F : (I → Circle) → ℝ) : ℝ :=
  XY.angleAverage (charge u v) (coupling a b u v J h σ) 1 F

theorem bracket_place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (F : (I → Circle) → ℝ) :
    bracket a b u v J h (place hab σ x) F = bracket a b u v J h σ F := by
  rw [bracket, coupling_place, bracket]

/-- The conditional magnetization `m i` along the field. -/
def magnet (σ : I → Spin N) (i : I) : ℝ :=
  radius a b (σ i) * bracket a b u v J h σ (fun x => XY.re (x i))

/-- The conditional transverse two-point function `K i j`. -/
def pair (σ : I → Spin N) (i j : I) : ℝ :=
  radius a b (σ i) * radius a b (σ j) * bracket a b u v J h σ (fun x => XY.im (x i) * XY.im (x j))

/-- The conditional difference `M i j` of the two two-point functions. -/
def split (σ : I → Spin N) (i j : I) : ℝ :=
  radius a b (σ i) * radius a b (σ j) * bracket a b u v J h σ (fun x => XY.re (x i * x j))

/-- The conditional three-point function with `X` at `i` and `Z` at `k` and `j`. -/
def triple (σ : I → Spin N) (i k j : I) : ℝ :=
  radius a b (σ i) * radius a b (σ k) * radius a b (σ j) *
    bracket a b u v J h σ (fun x => XY.re (x i) * XY.im (x k) * XY.im (x j))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
