module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Move

/-! Read the terminal scalar by joining two arbitrary bounded Borel
probes at the actual lattice plane. The exterior point is located at
three times the observation distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber band)
open Detection.Mixing (borel borel_zero bounded_square Priced)
open Detection.Positive.Cross (Frame)
open Detection.Positive.Opposite (turn)
open Stiffness.Markov (reindex reindex_symm integral_mirror_mul)
open CenterPlane (measurable_observed)
open Stress.Fixed.Construction.Displacement (coord_le)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {P : Fiber} {C : Frame P l}
  {p r : ι → ℕ} {a U : ℝ} {X : ι → Observable} {z : P.E}

def pairing (p : ℕ) (X Y : Observable) :=
  ∫ σ, X σ * Y (turn (shift (center (3*p)) σ)) ∂vacuum

theorem pairing_eq {n : ℕ} {X Y : Observable} (hX : IsBoundedObservable X)
    (hx : DependsOn X (box n : Set Site)) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box (2*n) : Set Site)) :
    pairing n X Y = ⟪borel n X,borel (2*n) Y⟫_ℝ := by
  let e := Detection.Positive.Transfer.move
  have ha := move_bound hX n
  have hb := move_bound hY (2*n)
  have h₁ : DependsOn X (Stiffness.Markov.lower 2 (n:ℤ)) :=
    hx.mono fun _ he => (coord_le he 2).2
  have h₂ : DependsOn Y (Stiffness.Markov.lower 2 (↑(2*n:ℕ):ℤ)) :=
    hy.mono fun _ he => (coord_le he 2).2
  have ht := integral_mirror_mul NonGaussian.Threshold.betaChi_pos
    Detection.Positive.Transfer.phase (bounded_square hb)
    (measurable_observed hb.1 (move_lower h₂)).stronglyMeasurable
    (bounded_square ha) (measurable_observed ha.1 (move_lower h₁)).stronglyMeasurable
  have hs := shifted_integral n (fun σ => X (reindex (e n).symm σ) *
    Y (turn (shift (center (2*n)) σ)))
  rw [L2.inner_def]
  refine Eq.trans (Eq.trans ?_ hs) (Eq.trans ?_ (ht.trans ?_))
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    have he : reindex (e n).symm (shift (center n) σ) = σ := reindex_symm (e n) σ
    have hg : shift (center (2*n)) (shift (center n) σ) = shift (center (3*n)) σ := by
      funext x
      refine congrArg σ ?_
      rw [← add_assoc,center,center,center,← Pi.single_add]
      congr 2
      omega
    dsimp only
    rw [he,hg]
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [turn_center,mul_comm]
    rfl
  refine integral_congr_ae ?_
  filter_upwards [borel_zero hX n,borel_zero hY (2*n)] with σ h₃ h₄
  rw [Real.inner_apply,h₃,h₄,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
