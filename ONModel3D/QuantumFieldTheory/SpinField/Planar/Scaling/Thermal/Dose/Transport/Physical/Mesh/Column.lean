module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Core

/-! One collection of disk realizations provides both the signed
family used for annular separation and the positive trials used in
the dilation comparison. The state list is prescribed on each mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Selection.Threshold (Fiber)
open Positive.Cross (Frame Requirement)
open Cross.Ratio (frame)
open Delete.Exterior (Motion)
open Cone (Realizes Member)
open Mixing (Order)

variable {P : Fiber} [CompleteSpace P.E] {G : Motion P}
    {U : Ultrafilter ℕ} {A : Frame P (U : Filter ℕ)} {N : ℕ → ℕ} {o : P.E}
    {D : Set (P.E →L[ℝ] P.E)} {T : P.E →L[ℝ] P.E} {χ : P.Charge} {a : ℝ}

def plain (P : Fiber) (U : Ultrafilter ℕ) (N : ℕ → ℕ) :
    Requirement P (U : Filter ℕ) N := fun _ _ _ => True

def LocalTest (P : Fiber) (D : Set (P.E →L[ℝ] P.E)) (T : P.E →L[ℝ] P.E) : Prop :=
  ‖T‖ ≤ 1 ∧ (∀ x ∈ P.positive, T x ∈ P.positive) ∧ T ∈ D

def Prepared (A : Frame P (U : Filter ℕ)) (G : Motion P) (N : ℕ → ℕ)
    (o : P.E) (D : Set (P.E →L[ℝ] P.E)) : Prop :=
  ∀ χ, Order P χ → ∀ T, LocalTest P D T → ∀ a > (0:ℝ),
    ∀ v : ℕ → ℕ → State, (∀ i, v 0 i = origin) → (∀ k, Member (frame A G a) (v k)) →
      ∃ b : Lattice U N a P χ, b.frame = frame A G a ∧
        Realizes b.frame (fun _ => origin) o ∧ b.action = T ∧ b.state = v

theorem Prepared.column (h : Prepared A G N o D)
    (ho : ∀ a > (0:ℝ), Realizes (frame A G a) (fun _ => origin) o)
    (hn : Tendsto N (U : Filter ℕ) atTop) (hχ : Order P χ) (hT : LocalTest P D T) :
    Cross.Model.Column A G o χ (plain P U N) hn T := by
  refine .of_forall fun j => ?_
  have ha := Axial.width_pos j
  obtain ⟨b,hb,hw,ht,_⟩ := h χ hχ T hT _ ha (fun _ _ => origin)
    (fun _ => rfl) (fun _ => ⟨o,ho _ ha⟩)
  exact ⟨b,hb,hw,ht,trivial⟩

theorem Prepared.slit [TopologicalSpace.SeparableSpace P.E] (h : Prepared A G N o D)
    (hn : Tendsto N (U : Filter ℕ) atTop) (ha : 0 < a)
    (hv : ∀ x, ∃ v, Realizes (frame A G a) v x)
    (ho : Realizes (frame A G a) (fun _ => origin) o)
    (hχ : Order P χ) (hT : LocalTest P D T) : Nonempty (Lift (frame A G a) N a T) := by
  refine Available.lift (χ := χ) ?_ hn ha hv ⟨o,ho⟩
  intro v h₁ h₂
  obtain ⟨b,hb,_,ht,hs⟩ := h χ hχ T hT _ ha v h₁ h₂
  exact ⟨b,hb,ht,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
