module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Bound

/-! Approximate a thermal exterior row weakly by digit matrices
supported away from the prescribed finite interior. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (rowOn)
open Light.Frequency (displacedSample displaced)
open Lower.Duality (sample_depth)
open Ultra (operators)
open scoped ComplexInnerProductSpace

variable (β : Band) {W : Ultrafilter (ℕ × ℕ)} {i : ℕ} {B C : Finset Sweep.Site}
    {X Y : Light.Ultra.operators Light.Wave.Layer} {K : ℝ}
    {S : ℕ → Whole β →L[ℂ] Whole β}

theorem truncate
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (hE : ∀ d, ∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed β E K (S d))
    (hS : ∀ x y : Whole β, Tendsto (fun d => inner ℂ x (S d y)) atTop
      (𝓝 (inner ℂ x (Edge.rowWeak β W i Y y))))
    (x y : Whole β) (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Whole β →L[ℂ] Whole β, Edge.Fixed β B K P ∧
      (∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed β E K Q) ∧
      ∀ j : ℤ, j.natAbs ≤ M →
        ‖displacedSample (step β) P Q x y N j -
          displacedSample (step β) (Edge.rowWeak β W i X) (Edge.rowWeak β W i Y) x y N j‖ ≤ ε := by
  obtain ⟨T, hT, ht⟩ := Edge.truncations β hW hX hK
  have hTlim := Edge.truncated_weak β hW hK ht (fun d => Edge.Fixed.bound β (hT d))
  obtain ⟨p,hp⟩ := sample_depth (M := M) (half_pos hε) fun j =>
    Lower.Crossing.sample_weak_first hTlim (step β) (Edge.rowWeak β W i Y) x y N j
  obtain ⟨q,hq⟩ := sample_depth (M := M) (half_pos hε) fun j =>
    Lower.Crossing.sample_weak_second hS (step β) (T p) x y N j
  refine ⟨T p,S q,hT p,hE q,fun j hj => ?_⟩
  calc
    _ ≤ ‖displacedSample (step β) (T p) (S q) x y N j -
          displacedSample (step β) (T p) (Edge.rowWeak β W i Y) x y N j‖ +
        ‖displacedSample (step β) (T p) (Edge.rowWeak β W i Y) x y N j -
          displacedSample (step β) (Edge.rowWeak β W i X) (Edge.rowWeak β W i Y) x y N j‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith only [hq j hj,hp j hj]

theorem displaced_bound
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (hE : ∀ d, ∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed β E K (S d))
    (hS : ∀ x y : Whole β, Tendsto (fun d => inner ℂ x (S d y)) atTop
      (𝓝 (inner ℂ x (Edge.rowWeak β W i Y y))))
    {odd : Bool} {m L : ℕ} {R : ℝ}
    (h : ∀ P Q : Whole β →L[ℂ] Whole β, Edge.Fixed β B K P →
      (∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed β E K Q) →
      ‖displaced (step β) P Q odd m L‖ ≤ R) :
    ‖displaced (step β) (Edge.rowWeak β W i X) (Edge.rowWeak β W i Y) odd m L‖ ≤ R := by
  let D := displaced (step β) (Edge.rowWeak β W i X) (Edge.rowWeak β W i Y) odd m L
  let D' (d : ℕ) := displaced (step β) (Edge.rowWeak β W i X) (S d) odd m L
  have hD (d : ℕ) : ‖D' d‖ ≤ R :=
    Edge.displaced_rowWeak_bound β hW hX hK (S d) odd m L (fun P hP => h P (S d) hP (hE d))
  have hR : 0 ≤ R := (norm_nonneg (D' 0)).trans (hD 0)
  have hlim (x y : Whole β) :
      Tendsto (fun d => ⟪x, D' d y⟫_ℂ) atTop (𝓝 ⟪x, D y⟫_ℂ) :=
    Light.Edge.displaced_inner_right (step β) (Edge.rowWeak β W i X) odd m L hS x y
  change ‖D‖ ≤ R
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hR fun x y hx hy => ?_
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm]
  apply le_of_tendsto (hlim y x).norm
  refine .of_forall fun d => ?_
  calc
    _ ≤ ‖y‖ * ‖D' d x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖D' d‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((D' d).le_opNorm x) (norm_nonneg _)
    _ = ‖D' d‖ := by rw [hx,hy,mul_one,one_mul]
    _ ≤ R := hD d

variable (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

include hW in
/-- A whole-plane exterior observation is a bounded weak limit of finite
matrices away from the entire interior, at fixed lattice spacing. -/
theorem finite_outside {Y : operators Light.Wave.Layer} {i : ℕ}
    {C : Finset Sweep.Site} {K : ℝ} (hy : Light.Edge.rowOutside W Y i C)
    (hK : ‖Edge.rowWeak β W i Y‖ < K) :
    ∃ S : ℕ → Whole β →L[ℂ] Whole β,
      (∀ d, ∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed β E K (S d)) ∧
      ∀ x y : Whole β, Tendsto (fun d => inner ℂ x (S d y)) atTop
        (𝓝 (inner ℂ x (Edge.rowWeak β W i Y y))) :=
  exterior β _ K (dense β _ hK) C (Edge.digit_commute_rowWeak β hW hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
