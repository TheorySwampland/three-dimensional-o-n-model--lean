module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Multiplet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Annulus

/-!
# Reading the annular collision at a single rotation generator

Only the rotation in the first coordinate plane is needed. On a
symmetric tensor it sends the xy entry to the diagonal difference
and sends the xx entry to minus twice the xy entry.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

open Collision

variable {Y : PointSource n} {β : ℝ} {F : Fin 3 → Fin 3 → E}

theorem zero_of_rotation (hF : Spin.Multiplet A L F) (he : Spin.test F c = x)
    (hz : ∀ k l, B (A.M 0 1 (F k l)) x = 0) : B x x = 0 := by
  have hr k l := hz k l
  simp only [hF.rotate] at hr
  calc
    B x x = B (Spin.test F c) x := by rw [he]
    _ = 0 := by
      cases c with
      | diagonal =>
        have ht := hr 0 1
        simpa [Spin.test, polarization, Fin.sum_univ_three, Spin.rotate, add_comm] using ht
      | shear =>
        have ht := hr 0 0
        simp [Spin.rotate, hF.symmetric 1 0] at ht
        simp [Spin.test, polarization, Fin.sum_univ_three, hF.symmetric 1 0]
        linarith only [ht]

structure Angular (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ β : ℝ) {n : ℕ → ℕ} (Y : PointSource n) (A : Action E) (B : Form E)
    (x : E) (F : Fin 3 → Fin 3 → E) where
  C : ℕ → Coefficient
  D : ℕ → Coefficient
  left : ∀ t, SymmetricTail (C t)
  right : ∀ t, SymmetricTail (D t)
  balance : ∀ i j k l, Small atTop (fun t =>
    C t i j k l + C t k j i l - (D t i l k j + D t k l i j))
  active : ∀ k l, Tendsto (fun t => rotation (C t) (turn 0 1) k l)
    atTop (𝓝 (B (A.M 0 1 (F k l)) x))
  passive : ∀ R : Tensor, R.transpose = -R → ∀ k l,
    ∃ P : Sweep ν z Δ β Y, Tendsto (fun t => rotation (D t) R k l) atTop (𝓝 P.value)

theorem Angular.zero (P : Angular ν z Δ β Y A B x F)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hY : Y.Degree 3)
    (hv : LowerVacuum ν (magneticTests z)) (h4 : Fourth ν a) (ha : 2 < a)
    (hF : Spin.Multiplet A L F) (he : Spin.test F c = x) : B x x = 0 := by
  have hall : Annular atTop P.C P.D := by
    refine ⟨P.left, P.right, P.balance, fun R hR k l => ?_⟩
    obtain ⟨G, hG⟩ := P.passive R hR k l
    rw [G.zero hν hS h ht hn hY hv h4 ha] at hG
    exact hG
  exact zero_of_rotation hF he fun k l =>
    tendsto_nhds_unique (P.active k l) (hall.active (turn_skew 0 1) k l)

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
