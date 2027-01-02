module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Iterate

/-! Each finite projected iteration represents the same number of true private generations on the original exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior

open Network Network.Flow Finset MeasureTheory Critical Reference
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Admissible Represents Moments)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Letter.Period.Magnetic.Recovery
open Network.Flow.Slot (Mass Local)
open Precision.Visit (Same together displacement)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v q B Δ : ℝ} {n k : ℕ}
    {D : Set (Point 2)} {L : Layout F u v n}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} {R : Mass F v →L[ℝ] ℝ}

open Letter.Period.Magnetic.Report (Step vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (step)
open Precision.Visit (Advances update_array read_children conditional read_integrable viewed
  read_equal flatten_word)

variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    (hμ : Stress.ConformalLaw μ Δ)
    (hR : Admits D B θ o hA hu R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)

open Letter.Period.Magnetic.Initial
open Recovery.Letter.Restart.Symmetry (Group3)
variable (ρ : Group3 →* Equiv.Perm A)
local notation "P" => Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ

include hR hμ hc hk

theorem steps (ht : S.η = θ) (hy : Measures D B θ hA hu R Δ μ Y U Z)
    (hZ : Letter.Period.Magnetic.Initial.Moments μ Z) (ha : Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y) (l : ℕ) :
    Measures D B θ hA hu R Δ μ ((S.action P S.op.base)^[l] Y) ((step Δ K)^[l] U) Z := by
  let X := fun n => (S.action P S.op.base)^[n] Y
  have hx (n : ℕ) : ∑ a, X n a = vacuum F u θ := by
    cases n with
    | zero => exact hs
    | succ n =>
      simp only [X,Function.iterate_succ_apply']
      rw [← ht]
      exact Calibration.Stationary.project_total ρ (S.update_total _ (X n))
  have hz (n : ℕ) : P (X n) = X n := by
    cases n with
    | zero => exact hp
    | succ n =>
      simp only [X,Function.iterate_succ_apply']
      exact Letter.Period.Magnetic.Initial.Orbit.idempotent ρ (S.update S.op.base (X n))
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact advance S hμ hR hc hk P ht ih hZ ha (hx l) (hz l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior
end
