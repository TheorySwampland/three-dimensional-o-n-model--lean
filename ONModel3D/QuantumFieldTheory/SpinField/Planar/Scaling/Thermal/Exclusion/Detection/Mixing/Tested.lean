module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Short

/-! A single exterior test estimate for arbitrary bounded Borel
observables. Its constant is measured in the original free prediction
norm and is independent of the radial energies of the tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Positive.Cross (Frame Space)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {P : Fiber}
    {r p : ι → ℕ} {X : ι → Observable} {A B U : ℝ}

def Priced (l : Filter ι) (r : ι → ℕ) (X : ι → Observable) (U : ℝ) : Prop :=
  ∀ᶠ i in l, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (r i) : Set Site) ∧
    prediction (X i) (r i) ≤ U

theorem Priced.bound (ht : Current.BoundedTwist) (hr : ∀ᶠ i in l, 2 ≤ r i)
    (hp : ∀ᶠ i in l, 8 * r i < p i) (hu : 0 < U) (hx : Priced l r X U) :
    ∃ A > (0:ℝ), ∀ᶠ i in l, ‖borel (p i) (X i)‖ ≤ A := by
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  refine ⟨D * U,mul_pos hD hu,?_⟩
  filter_upwards [hr,hp,hx] with i hi h₁ h₂
  rw [borel_norm h₂.1 h₂.2.1 (by omega)]
  exact (mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi (by omega) hD
    (hd _ hi) h₂.1 h₂.2.1 h₁).trans (mul_le_mul_of_nonneg_left h₂.2.2 hD.le)

variable [CompleteSpace P.E] {T : P.E →L[ℝ] P.E}

/-- The exterior scalar bound on a dense family of tests. -/
def Tested (C : Frame P l) (T : P.E →L[ℝ] P.E) (r p : ι → ℕ) (B : ℝ) : Prop :=
  ∃ Z : Set P.E, Dense Z ∧ ∀ X : ι → Observable, ∀ U > (0:ℝ), Priced l r X U →
    ∀ z ∈ Z, ∀ ε > (0:ℝ), ∀ᶠ i in l, |⟪borel (p i) (X i),C.lift i z⟫_ℝ| ≤
      B*U * ‖adjoint T z‖ + ε

theorem Tested.factor {C : Frame P (u : Filter ι)} (h : Tested C T r p B)
    (ht : Current.BoundedTwist) (hr : ∀ᶠ i in u, 2 ≤ r i) (hp : ∀ᶠ i in u, 8*r i < p i)
    (hi : Function.Injective T) (hb : 0 ≤ B)
    (hu : 0 < U) (hx : Priced ↑u r X U) :
    ∃ x : P.E, ‖x‖ ≤ B*U ∧ Projection C (fun i => borel (p i) (X i)) (T x) := by
  obtain ⟨A,hA,hv⟩ := hx.bound ht hr hp hu
  obtain ⟨η,_,hη⟩ := project C hA.le hv
  obtain ⟨Z,hZ,hf⟩ := h
  have hz (z) (hz : z ∈ Z) : |⟪η,z⟫_ℝ| ≤ B*U * ‖adjoint T z‖ :=
    le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto (hη z).abs (hf _ _ hu hx _ hz _ hε)
  obtain ⟨x,hx,he⟩ := recover hi (mul_nonneg hb hu.le) hZ hz
  exact ⟨x,hx,he.symm ▸ hη⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
