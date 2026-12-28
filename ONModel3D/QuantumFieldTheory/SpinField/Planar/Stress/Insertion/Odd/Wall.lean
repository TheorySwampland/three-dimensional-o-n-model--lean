module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! An odd local magnetic reading paired with a bounded exterior word.
All constants are independent of the two lattice radii. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.Displacement.Odd
open Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r L : ℕ}
    {B M q : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

def Exterior (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : ℕ) (C : ℝ) : Prop :=
  ∃ out, ExteriorWallBound ν out 0 L C

theorem exterior_eventually (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop, Exterior ν L C := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  obtain ⟨A, hA, ha⟩ := WallGate.cost_outer ht
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  filter_upwards [eventually_ge_atTop 2, ha] with r hr h
  obtain ⟨q,hq,_⟩ := WallGate.exterior_bound hν (by omega) hC hA (hc r hr) h 0
  exact ⟨q,hq⟩

theorem Exterior.odd_bound {C D : ℝ} (h : Exterior ν L C)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hL : 0 < L)
    (hx : Signs r X) (hM : 0 < M) (hb : ∀ σ, |X σ| ≤ M)
    (hw : WallPower q B r (.axial 0)) (hl : 2*r ≤ L)
    (hy : IsBoundedObservable Y) (hs : DependsOn Y (box (8*L) : Set Site)ᶜ)
    (hD : 0 < D) (hd : ∀ σ, |Y σ| ≤ D) :
    |∫ σ, (X σ - reflect X σ) * Y σ ∂ν.toMeasure| ≤
      C * (6 * bound B q r L M) * D := by
  obtain ⟨out,ho⟩ := h
  have hz : DependsOn (X - reflect X) (box L : Set Site) := by
    apply dependsOn_box_mono (show r ≤ L by omega)
    exact fun _ _ he => congrArg₂ (· - ·) (hx.support he) (hx.reflected.support he)
  have he : DependsOn Y {u | u - 0 ∉ box (8*L)} := by
    exact fun _ _ h => hs fun x hm => h x (by simpa using hm)
  have hu := ho.estimate hν hL (hx.bounded.sub hx.reflected.bounded) hz hy he
  have hi : (∫ σ, |Y σ| ∂out.toMeasure) ≤ D := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hy.integrable out).abs (integrable_const _) hd
  have hu' : ∀ σ : SpinConfiguration 2, moveSpin 0 σ = σ := fun σ => by
    funext x
    simp [moveSpin]
  simp only [hu',Pi.sub_apply] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left hi
    (mul_nonneg hC.le (prediction_nonneg _ _))).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hx.prediction_le hw hM hb hl) hC.le) hD.le

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
