module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A signed local reading may first be replaced by its wall prediction.
Cutting the fourfold box then costs a fixed multiple of its first moment,
even for a signed exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen.Positive.Exterior

/-- A local observable with its location and prediction radius. -/
structure Hole where
  x : Site
  n : ℕ
  X : Observable
  large : 5 ≤ n
  bounded : IsBoundedObservable X
  support : DependsOn X (box n : Set Site)

namespace Hole

variable (b : Hole)

def guard := move b.x (box (8*b.n))

def core := move b.x (box (4*b.n))

def value : Observable := b.X ∘ shift b.x

def projected : Observable := gibbsAverage (box (b.n-1)) b.X ∘ shift b.x

def charge := prediction b.X b.n

theorem core_subset : b.core ⊆ b.guard := moved_box _ (by omega)

theorem charge_nonneg : 0 ≤ b.charge := prediction_nonneg _ _

theorem value_bounded : IsBoundedObservable b.value := b.bounded.translate b.x

theorem projected_bounded : IsBoundedObservable b.projected :=
  (b.bounded.gibbsAverage _).translate b.x

theorem value_support : DependsOn b.value (b.guard : Set Site) :=
  (shift_dependsOn b.support b.x).mono (Finset.coe_subset.mpr (moved_box _ (by omega)))

theorem projected_local :
    DependsOn (gibbsAverage (box (b.n-1)) b.X) (box b.n : Set Site) :=
  (wall_dependsOn (by have := b.large; omega) b.bounded.1 b.support).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem projected_support : DependsOn b.projected (b.guard : Set Site) :=
  (shift_dependsOn b.projected_local b.x).mono (Finset.coe_subset.mpr (moved_box _ (by omega)))

theorem replace {D : Finset Site} {H : Observable} (hd : b.guard ⊆ D)
    (hH : IsBoundedObservable H) (hs : DependsOn H (↑(D \ b.guard) : Set Site)) :
    (∫ σ, b.value σ * H σ ∂(Report.freeLaw D).toMeasure) =
      ∫ σ, b.projected σ * H σ ∂(Report.freeLaw D).toMeasure := by
  have hp := b.large
  have hn : neighborhood (move b.x (box (b.n-1))) ⊆ D :=
    (moved_neighborhood b.x _).trans ((moved_box b.x (by omega)).trans hd)
  have hr : DependsOn H (↑(move b.x (box (b.n-1))) : Set Site)ᶜ :=
    hs.mono fun _ he hn' => (Finset.mem_sdiff.mp he).2
      (moved_box b.x (by omega : b.n-1 ≤ 8*b.n) hn')
  have h := Report.integral_free_update hn (X := b.X ∘ shift b.x) b.value_bounded hH hr
  rw [← gibbsAverage_shift b.bounded.1] at h
  exact h

end Hole

/-- The cut can be repeated in arbitrary smaller volumes. -/
structure Rate (C : ℝ) : Prop where
  pos : 0 < C
  bound : ∀ (b : Hole) {D : Finset Site} {H : Observable}, b.guard ⊆ D →
    IsBoundedObservable H → DependsOn H (↑(D \ b.guard) : Set Site) →
      (∫ σ, |b.projected σ| * |H σ| ∂(Report.freeLaw D).toMeasure) ≤
        C * b.charge * ∫ σ, |H σ| ∂(Report.freeLaw (D \ b.core)).toMeasure

theorem rate : ∃ C : ℝ, Rate C := by
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  obtain ⟨A,hA,ha⟩ := outer_cost Current.bounded_twist
  refine ⟨C*A,mul_pos hC hA,?_⟩
  intro b D H hd hH hs
  have hp := b.large
  have h := two hC hA (L := b.n) (y := b.x) (by omega) hd (hc _ (by omega))
    (ha _ hp D b.x) (b.bounded.gibbsAverage _) b.projected_local hH hs
  rw [← prediction_wall b.bounded.1,← mul_assoc] at h
  exact h

theorem Rate.single {C : ℝ} (h : Rate C) (b : Hole) {D : Finset Site} {H : Observable}
    (hd : b.guard ⊆ D) (hH : IsBoundedObservable H) (hs : DependsOn H (↑(D \ b.guard) : Set Site)) :
    |∫ σ, b.value σ * H σ ∂(Report.freeLaw D).toMeasure| ≤
      C * b.charge * ∫ σ, |H σ| ∂(Report.freeLaw (D \ b.core)).toMeasure := by
  rw [b.replace hd hH hs]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  exact h.bound b hd hH hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
