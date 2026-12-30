module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Center
import Mathlib.Tactic.Linarith

/-! Average over the two independent color reflections. The average is
self-adjoint in the full state and contractive in the wall prediction of
a local observable. The centered average has the strict even-sector decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far

open Critical Filter MeasureTheory NonGaussian
open Planar.Stress.Fixed
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Gap (pairing)
open Planar.Stress.Fixed.Construction.Mesh.Grid (centered)
open Report.Projection (average_bounded average_support turn turn_sq)
open Current.Lattice.Sector (turn_free prediction_turn bounded_turn)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {X Y : Observable} {n : ℕ}

def project (X : Observable) : Observable := Fold.average 1 (Fold.average 0 X)

theorem internal (X : Observable) : Fold.Internal (project X) := by
  intro e σ τ h
  exact Report.Projection.both_internal X (Fold.signs e) ⟨e,Fold.signs_apply e⟩ σ τ
    fun x => by ext i; exact (h x i).trans (Fold.signs_apply e _ i).symm

theorem project_bounded (hX : IsBoundedObservable X) : IsBoundedObservable (project X) :=
  average_bounded _ (average_bounded _ hX)

theorem project_support (hs : DependsOn X (box n : Set Site)) :
    DependsOn (project X) (box n : Set Site) :=
  average_support _ (average_support _ hs)

private theorem average_price (j : Fin 2) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box n : Set Site)) (hn : 0 < n) :
    prediction (Fold.average j X) n ≤ prediction X n := by
  rw [Fold.average,prediction_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := prediction_add_le hX (bounded_turn hX j) n
  rw [prediction_turn hX hs hn] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem project_price (hX : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hn : 0 < n) : prediction (project X) n ≤ prediction X n :=
  (average_price 1 (average_bounded 0 hX) (average_support 0 hs) hn).trans (average_price 0 hX hs hn)

private theorem average_pairing (hν : IsFreeBoundaryState betaChi ν) (j : Fin 2)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    pairing ν (Fold.average j X) Y = pairing ν X (Fold.average j Y) := by
  have he := turn_free hν j (fun σ => X σ * Y (turn j σ))
  simp only [turn_sq] at he
  change (∫ σ, (1/2 * (X σ + X (turn j σ))) * Y σ ∂ν.toMeasure) =
    ∫ σ, X σ * (1/2 * (Y σ + Y (turn j σ))) ∂ν.toMeasure
  simp only [mul_assoc,mul_left_comm (X _) (1/2)]
  rw [integral_const_mul,integral_const_mul]
  simp only [add_mul,mul_add]
  rw [integral_add ((hX.mul hY).integrable _) (((bounded_turn hX j).mul hY).integrable _),
    integral_add ((hX.mul hY).integrable _) ((hX.mul (bounded_turn hY j)).integrable _),he]

theorem centered_pairing (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    pairing ν (centered ν (project X)) Y =
      pairing ν X (Fold.average 0 (Fold.average 1 Y)) -
        (∫ σ, project X σ ∂ν.toMeasure) * ∫ σ, Y σ ∂ν.toMeasure := by
  have he := (average_pairing hν 1 (average_bounded 0 hX) hY).trans
    (average_pairing hν 0 hX (average_bounded 1 hY))
  rw [← he]
  simp only [pairing,centered,sub_mul]
  rw [integral_sub (((project_bounded hX).mul hY).integrable _)
    ((hY.integrable ν).const_mul _),integral_const_mul]
  rfl

theorem gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ g C : ℝ, 1 < g ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Observable,
      IsBoundedObservable X → DependsOn X (box n : Set Site) → ∀ l : ℕ, n ≤ l →
        prediction (centered ν (project X)) l ≤ C * ((n:ℝ)/l)^g * prediction X n := by
  obtain ⟨g,C,hg,hC,h⟩ := Current.Lattice.Sector.Moment.gain hν ht
  refine ⟨g,C,hg,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hi hn X hX hs l hl
  exact (hi _ (project_bounded hX) (project_support hs) (Or.inl (internal X)) l hl).trans
    (mul_le_mul_of_nonneg_left (project_price hX hs hn) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far
end
