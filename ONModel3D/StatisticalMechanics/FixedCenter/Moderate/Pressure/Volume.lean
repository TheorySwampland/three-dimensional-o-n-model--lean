module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Input
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The derivatives of the level, the excess and the pressure in the field and in the
anisotropy, and their bounds by the spread, moderate.md, section 6, items 2 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_const_mul mean_sub mean_add mean_const mean_mono variance_nonneg
  covariance_sub covariance_add abs_mean_le mean_le)
open Large.Response (covariance_sq_le)
open Compare (continuous_coord)

variable {N : ℕ+} {β : ℝ} {a b c d : Fin N} {k : ℕ} {s h : ℝ}

theorem continuous_dyadic (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) :
    Continuous (dyadicAction β a b k s h) :=
  Compare.continuous_pendant β (dyadicProjection k) a b s h

/-- The volume of the dyadic torus. -/
def volume (k : ℕ) : ℝ := Fintype.card (DyadicTorus k)

theorem volume_pos (k : ℕ) : 0 < volume k :=
  Nat.cast_pos.mpr (Fintype.card_pos (α := DyadicTorus k))

theorem level_eq : level β a b k s h = mean (dyadicAction β a b k s h) (field a) / volume k := by
  have h1 := mean_total (β := β) (p := dyadicProjection k) (a := a) (b := b) (s := s) (h := h)
    (f := fun x : Spin N => x.val a)
      ((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal)
  rw [eq_div_iff (volume_pos k).ne', mul_comm]
  exact h1.symm

theorem square_eq (c : Fin N) : mean (dyadicAction β a b k s h) (fun σ => (σ (.inr 0)).val c ^ 2) =
    mean (dyadicAction β a b k s h) (square c) / volume k := by
  have h1 := mean_total (β := β) (p := dyadicProjection k) (a := a) (b := b) (s := s) (h := h)
    (f := fun x : Spin N => x.val c ^ 2)
      (((EuclideanSpace.proj c).continuous.comp continuous_subtypeVal).pow 2)
  rw [eq_div_iff (volume_pos k).ne', mul_comm]
  exact h1.symm

theorem planar_square (hab : a ≠ b) (hc : c ∈ outer a b) :
    mean (dyadicAction β a b k s h) (fun σ => planar a b (σ (.inr 0))) =
      1 - ((N : ℕ) - 2) * mean (dyadicAction β a b k s h) fun σ => (σ (.inr 0)).val c ^ 2 :=
  mean_planar hab hc

theorem excess_planar : excess β a b c k s h =
    mean (dyadicAction β a b k s h) (fun σ => planar a b (σ (.inr 0))) -
      2 * mean (dyadicAction β a b k s h) fun σ => (σ (.inr 0)).val c ^ 2 := by
  rw [← mean_const_mul]
  exact mean_sub _ (((continuous_coord _ a).pow 2).add ((continuous_coord _ b).pow 2))
    (((continuous_coord _ c).pow 2).const_mul 2) (continuous_dyadic β a b k s h)

theorem planar_eq (hab : a ≠ b) (hc : c ∈ outer a b) :
    mean (dyadicAction β a b k s h) (plane a b) / volume k =
      2 / (N : ℕ) + ((N : ℕ) - 2) / (N : ℕ) * excess β a b c k s h := by
  have hN : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  have h1 := mean_total (β := β) (p := dyadicProjection k) (a := a) (b := b) (s := s) (h := h)
    (f := planar a b) ((((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal).pow 2).add
      (((EuclideanSpace.proj b).continuous.comp continuous_subtypeVal).pow 2))
  rw [excess_planar, planar_square hab hc, div_eq_iff (volume_pos k).ne']
  refine h1.trans ?_
  change volume k * mean (dyadicAction β a b k s h) (fun σ => planar a b (σ (.inr 0))) = _
  rw [planar_square hab hc]
  field_simp
  ring

theorem excess_eq (hab : a ≠ b) (hc : c ∈ outer a b) : excess β a b c k s h =
    1 - (N : ℕ) / volume k * mean (dyadicAction β a b k s h) (square c) := by
  rw [excess_planar, planar_square hab hc, square_eq]
  ring

section Derivative

theorem action_field (s h : ℝ) : dyadicAction β a b k s h =
    fun σ => dyadicAction β a b k s 0 σ + h * field a σ := by
  funext σ
  simp only [dyadicAction, pendantAction, field]
  ring

theorem action_plane (s h : ℝ) : dyadicAction β a b k s h =
    fun σ => dyadicAction β a b k 0 h σ + s * plane a b σ := by
  funext σ
  simp only [dyadicAction, pendantAction, plane]
  ring

theorem mean_deriv_field {F : (Vertex (DyadicTorus k) → Spin N) → ℝ} (hF : Continuous F)
    (s h : ℝ) : HasDerivAt (fun h => mean (dyadicAction β a b k s h) F)
      (covariance (dyadicAction β a b k s h) F (field a)) h := by
  rw [funext fun h => congrArg (mean · F) (action_field s h), action_field s h]
  exact mean_deriv (continuous_dyadic β a b k s 0) hF (continuous_field a) h

theorem mean_deriv_plane {F : (Vertex (DyadicTorus k) → Spin N) → ℝ} (hF : Continuous F)
    (s h : ℝ) : HasDerivAt (fun s => mean (dyadicAction β a b k s h) F)
      (covariance (dyadicAction β a b k s h) F (plane a b)) s := by
  rw [funext fun s => congrArg (mean · F) (action_plane s h), action_plane s h]
  exact mean_deriv (continuous_dyadic β a b k 0 h) hF (continuous_plane a b) s

/-- The pressure of the torus with pendants. -/
def pressure (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) : ℝ :=
  Real.log (partition (dyadicAction β a b k s h)) / volume k

theorem pressure_deriv_field (s h : ℝ) : HasDerivAt
    (fun h => Real.log (partition (dyadicAction β a b k s h)) / volume k)
    (level β a b k s h) h := by
  rw [level_eq, funext fun h => congrArg (fun H => Real.log (partition H) / volume k)
    (action_field s h), action_field s h]
  exact (log_partition_deriv (continuous_dyadic β a b k s 0) (continuous_field a) h).div_const _

theorem pressure_deriv_plane (hab : a ≠ b) (hc : c ∈ outer a b) (s h : ℝ) :
    HasDerivAt (fun s => Real.log (partition (dyadicAction β a b k s h)) / volume k)
      (2 / (N : ℕ) + ((N : ℕ) - 2) / (N : ℕ) * excess β a b c k s h) s := by
  rw [← planar_eq hab hc, funext fun s => congrArg (fun H => Real.log (partition H) / volume k)
    (action_plane s h), action_plane s h]
  exact (log_partition_deriv (continuous_dyadic β a b k 0 h) (continuous_plane a b) s).div_const _

theorem level_deriv_field (s h : ℝ) : HasDerivAt (fun h => level β a b k s h)
    (covariance (dyadicAction β a b k s h) (field a) (field a) / volume k) h := by
  simp only [level_eq]
  exact (mean_deriv_field (continuous_field a) s h).div_const _

theorem level_deriv_plane (s h : ℝ) : HasDerivAt (fun s => level β a b k s h)
    (covariance (dyadicAction β a b k s h) (field a) (plane a b) / volume k) s := by
  simp only [level_eq]
  exact (mean_deriv_plane (continuous_field a) s h).div_const _

theorem excess_deriv_field (hab : a ≠ b) (hc : c ∈ outer a b) (s h : ℝ) :
    HasDerivAt (fun h => excess β a b c k s h)
      (-((N : ℕ) / volume k * covariance (dyadicAction β a b k s h) (square c) (field a))) h := by
  simp only [excess_eq hab hc]
  exact ((mean_deriv_field (continuous_square c) s h).const_mul _).const_sub 1

theorem excess_deriv_plane (hab : a ≠ b) (hc : c ∈ outer a b) (s h : ℝ) :
    HasDerivAt (fun s => excess β a b c k s h)
      (-((N : ℕ) / volume k * covariance (dyadicAction β a b k s h) (square c) (plane a b))) s := by
  simp only [excess_eq hab hc]
  exact ((mean_deriv_plane (continuous_square c) s h).const_mul _).const_sub 1

theorem level_mono (s : ℝ) : Monotone fun h => level β a b k s h :=
  monotone_of_hasDerivAt_nonneg (fun h => level_deriv_field s h) fun h =>
    div_nonneg (variance_nonneg (continuous_dyadic β a b k s h) (continuous_field a))
      (volume_pos k).le

theorem level_le_one : level β a b k s h ≤ 1 :=
  mean_le (continuous_dyadic β a b k s h) (continuous_coord _ a) fun _ =>
    (le_abs_self _).trans (Large.Response.abs_coord_le _ a)

theorem level_continuous (s : ℝ) : Continuous fun h => level β a b k s h :=
  continuous_iff_continuousAt.mpr fun h => (level_deriv_field s h).continuousAt

end Derivative

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
