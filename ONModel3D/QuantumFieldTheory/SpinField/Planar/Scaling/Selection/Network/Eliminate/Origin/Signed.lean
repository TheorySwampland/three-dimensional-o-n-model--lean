module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Reflect

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Construction (cubeWall)
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Plane.Projection (operator represents bound)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

/-- The original signed exterior estimate is needed only on one
intermediate wall. The additive error can depend on the common
pointwise bound of the tests. -/
def Signed (ν : ProbabilityMeasure Ω) (X : ℕ → Observable) (N : ℕ → ℕ) (B : ℝ) : Prop :=
  ∀ (M ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ H : Observable, IsBoundedObservable H →
    (∀ σ, |H σ| ≤ M) → DependsOn H (cubeWall (N n) : Set Site) →
    |∫ σ, X n σ * H σ ∂ν.toMeasure| ≤ B * Cube.l2 ν.toMeasure H + ε

variable {ν : ProbabilityMeasure Ω} {B t : ℝ} {r N : ℕ → ℕ} {X : ∀ i, Wall.Test (r i)}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}

theorem Signed.boundary (h : Signed ν (fun i => (X i).val) N B)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) (hr : ∀ᶠ n in atTop, r n < N n)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Y : Observable, IsBoundedObservable Y → (∀ σ, |Y σ| ≤ M) →
      DependsOn Y (box (N n) : Set Site)ᶜ →
      |∫ σ, (X n).val σ * Y σ ∂ν.toMeasure| ≤
        B * Cube.l2 ν.toMeasure (ν.toMeasure[Y | Recovery.Cell.information (box (N n))]) + ε := by
  filter_upwards [hr,h M ε hε] with n hn hw Y hY hb hs
  obtain ⟨H,hH,hb',hs',he,hq⟩ := Boundary.on_wall hν (X n) hY hb hs hn
  rw [he]
  exact (hw H hH hb' hs').trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) hB) _)

theorem l2_predict {Α : Type*} {I : MeasurableSpace Α} [m : MeasurableSpace Α]
    {p : Measure Α} [IsFiniteMeasure p] (hi : I ≤ m) (x : Lp ℝ 2 p) :
    Cube.l2 p (p[⇑x | I]) = ‖operator p hi x‖ := by
  have hf := (Lp.memLp x).condExp (m := I) one_le_two
  rw [Cube.l2_eq_norm hf]
  exact congrArg norm (Lp.ext (hf.coeFn_toLp.trans (represents hi x).symm))


theorem Signed.exterior (h : Signed ν (fun i => (X i).val) N B)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) (hr : ∀ᶠ n in atTop, r n < N n)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Y : Observable, IsBoundedObservable Y → (∀ σ, |Y σ| ≤ M) →
      DependsOn Y (box (N n) : Set Site)ᶜ →
      |∫ σ, (X n).val σ * Y σ ∂ν.toMeasure| ≤ B * Cube.l2 ν.toMeasure Y + ε := by
  filter_upwards [h.boundary hν hB hr M hε] with n h' Y hY hb hs
  refine (h' Y hY hb hs).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hB) _)
  let hi := Recovery.Cell.information_le (box (N n) : Set Site)
  have hm := Current.Lattice.Layer.bounded_memLp hY ν
  have he := condExp_congr_ae (m := Recovery.Cell.information (box (N n))) hm.coeFn_toLp
  have hc : Cube.l2 ν.toMeasure (ν.toMeasure[⇑(hm.toLp Y) | Recovery.Cell.information (box (N n))]) =
      Cube.l2 ν.toMeasure (ν.toMeasure[Y | Recovery.Cell.information (box (N n))]) :=
    congrArg Real.sqrt (integral_congr_ae (he.fun_comp (fun t : ℝ => t^2)))
  rw [Cube.l2_eq_norm hm,← hc,l2_predict hi]
  exact bound hi _

theorem Signed.estimate (h : Signed ν (fun i => (X i).val) N B)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) (hr : ∀ᶠ n in atTop, r n < N n)
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (ht : 0 < t)
    (hn : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (q : Recovery.Plane.Realization ρ ν.toMeasure μ π G
      (fun n => Recovery.Strong.Mesh.field S z (a n))) :
    Estimate ν (fun i => (X i).val) ρ μ π G N (Cube.region t) B := by
  intro Y ε hε
  obtain ⟨M,hM⟩ := Y.bound
  have hc := Cube.coupled_norm_limit hν hS ha hl hμ ht hn q.mesh q.field q.limit
    (Lp.memLp Y.magnetic) (fun n => Current.Lattice.Layer.bounded_memLp (Y.bounded n) ν)
    Y.strong.limit
  rw [l2_predict (info_le (Cube.region t))] at hc
  filter_upwards [h.boundary hν hB hr M (half_pos hε),Y.outside,
    (hc.const_mul B).eventually_le_const (lt_add_of_pos_right _ (half_pos hε))]
      with n hb hs he
  refine (hb (Y.value n) (Y.bounded n) (hM n) hs).trans ?_
  exact (add_le_add_left he _).trans_eq (by rw [add_assoc,add_halves])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin
end
