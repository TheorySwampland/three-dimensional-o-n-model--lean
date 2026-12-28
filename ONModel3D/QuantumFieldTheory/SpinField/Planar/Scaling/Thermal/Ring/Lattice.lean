module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Variance

/-! A critical free XY system weakened on the closed annulus of
`temperature/belt.md`. Every altered bond has both endpoints in the
annulus. The infinite-volume perturbation is a finite tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open XY.Current (internalBonds mem_internal)

variable {K R : ℕ} {Λ : Finset Site} {b b' : ℝ}

/-- Only nearest-neighbor bonds internal to this closed band are changed. -/
def band (K R : ℕ) : Finset Site :=
  (box ((K - 1) * R)).filter fun x => 2 * (R : ℝ) ≤ ‖x‖

theorem mem_band {x : Site} :
    x ∈ band K R ↔ 2 * (R : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ ((K - 1 : ℕ) : ℝ) * R := by
  rw [band, Finset.mem_filter, Critical.mem_box_norm, Nat.cast_mul, and_comm]

theorem band_subset (K R : ℕ) : band K R ⊆ box (K * R) :=
  (Finset.filter_subset _ _).trans (Critical.Cut.box_subset
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))

def coupling (K R : ℕ) (b : ℝ) (e : LatticeBond) : ℝ :=
  if e ∈ internalBonds (band K R) then b else betaChi

def graph (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b) :
    Bridge.Graph ↥Λ ↥(internalBonds Λ) where
  left := (Bridge.freeGraph betaChi_pos.le Λ).left
  right := (Bridge.freeGraph betaChi_pos.le Λ).right
  coupling e := coupling K R b e.val
  nonneg _ := ite_nonneg hb betaChi_pos.le

theorem graph_mono (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b) (hle : b ≤ b') :
    (graph Λ K R hb).coupling ≤ (graph Λ K R (hb.trans hle)).coupling := by
  intro e
  simp only [graph, coupling]
  split
  · exact hle
  · exact le_rfl

theorem graph_le (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b) (hle : b ≤ betaChi) :
    (graph Λ K R hb).coupling ≤ (Bridge.freeGraph betaChi_pos.le Λ).coupling :=
  fun e => by
    change coupling K R b e.val ≤ betaChi
    unfold coupling
    split
    · exact hle
    · exact le_rfl

/-- Logarithm of the unnormalized local change of density. -/
def shift (K R : ℕ) (b : ℝ) (σ : SpinConfiguration 2) : ℝ :=
  ∑ e ∈ internalBonds (band K R),
    (b - betaChi) * XY.re (XY.point (σ e.1) / XY.point (σ (target e)))

theorem continuous_shift (K R : ℕ) (b : ℝ) : Continuous (shift K R b) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (XY.continuous_re.comp
    ((XY.point.continuous.comp (continuous_apply e.1)).div'
      (XY.point.continuous.comp (continuous_apply (target e)))))

/-- The physical annular perturbation of the critical infinite-volume law. -/
def state (K R : ℕ) (b : ℝ) : ProbabilityMeasure (SpinConfiguration 2) :=
  ⟨(XY.freeState betaChi).toMeasure.tilted (shift K R b),
    isProbabilityMeasure_tilted ((continuous_shift K R b).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _))⟩

@[simp] theorem state_critical (K R : ℕ) : state K R betaChi = XY.freeState betaChi := by
  apply ProbabilityMeasure.toMeasure_injective
  change (XY.freeState betaChi).toMeasure.tilted (shift K R betaChi) = _
  rw [show shift K R betaChi = 0 by funext σ; simp [shift], tilted_zero]

/-- Logarithm of the finite-volume weight in full lattice coordinates. -/
def energy (Λ : Finset Site) (K R : ℕ) (b : ℝ) (z : Site → Circle) : ℝ :=
  ∑ e ∈ internalBonds Λ, coupling K R b e * XY.re (z e.1 / z (target e))

theorem angle_energy (K R : ℕ) (hb : 0 ≤ b) (z : Site → Circle) :
    XY.angleWeight (graph Λ K R hb).charge (graph Λ K R hb).coupling 1
      (fun x => z x.val) = Real.exp (energy Λ K R b z) := by
  rw [XY.angleWeight, energy, ← Finset.sum_coe_sort (internalBonds Λ)]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [Pi.one_apply, mul_one]
  rfl

theorem energy_eq (hΛ : band K R ⊆ Λ) (b : ℝ) (σ : SpinConfiguration 2) :
    energy Λ K R b (XY.point ∘ σ) = shift K R b σ +
      energy Λ K R betaChi (XY.point ∘ σ) := by
  rw [← sub_eq_iff_eq_add, energy, energy, ← Finset.sum_sub_distrib, shift]
  symm
  refine (Finset.sum_congr rfl (g := fun e =>
    coupling K R b e * XY.re ((XY.point ∘ σ) e.1 / (XY.point ∘ σ) (target e)) -
    coupling K R betaChi e * XY.re ((XY.point ∘ σ) e.1 / (XY.point ∘ σ) (target e))) ?_).trans
    (Finset.sum_subset (XY.Current.internal_mono hΛ) ?_)
  · intro e he
    rw [coupling, coupling, ite_eq_left he, ite_eq_left he, sub_mul]
    rfl
  · intro e _ he
    rw [coupling, coupling, ite_eq_right he, ite_eq_right he, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
