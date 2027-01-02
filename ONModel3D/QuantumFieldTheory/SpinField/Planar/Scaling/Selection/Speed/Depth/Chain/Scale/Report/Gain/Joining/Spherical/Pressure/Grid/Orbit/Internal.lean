module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign

/-! The internal sign is diagonal on cells. It commutes with the fixed
empty vector subtraction, the scalar correction and every first assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum

def action (n : ℕ) (ha : 0 ≤ A) (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E) :
    Body n ha (W₀) →L[ℝ] Body n ha (W₀) :=
  (canvas n ha).act ℝ ℝ (fun _ => f.toContinuousLinearEquiv.toContinuousLinearMap)

variable (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E)

theorem apply (i : Finset (Cell n)) (v : Body n ha (W₀)) :
    Record.coordinate i (action n ha f v) = f (Record.coordinate i v) := by
  by_cases hi : i ∈ (canvas n ha).live
  · exact (canvas n ha).read_act ℝ ℝ (fun _ => f.toContinuousLinearEquiv.toContinuousLinearMap)
      v i hi
  have h : ∀ y : Body n ha (W₀), Record.coordinate i y = 0 := by
    intro y
    rw [Record.coordinate,Canvas.atSet,dite_eq_right hi]
    rfl
  rw [h,h,map_zero]

theorem contract (v : Body n ha (W₀)) : ‖action n ha f v‖ ≤ ‖v‖ := by
  have h : ‖f.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
      (f.norm_map z).trans_le (one_mul _).symm.le
  exact ((action n ha f).le_of_opNorm_le
    ((canvas n ha).norm_act ℝ ℝ _ zero_le_one fun _ _ => h) v).trans_eq (one_mul _)

theorem insert (i : Finset (Cell n)) (z : W₀) :
    action n ha f (put ha i z) = put ha i (f z) :=
  (canvas n ha).send_act ℝ ℝ (fun _ => f.toContinuousLinearEquiv.toContinuousLinearMap) i z

structure Commutes (w : Stage M E U n b ha c D B)
    (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E) : Prop where
  total : Total f
  packet : ∀ j, Packet f w.S (w.P j)
  point : ∀ i z, f (w.point i z) = w.point i (f z)

variable {f} {w : Stage M E U n b ha c D B} (h : Commutes w f)

include h in
theorem alone (i : Finset (Cell (n*b))) (z : W₀) :
    f (w.aloneOp i z) = w.aloneOp i (f z) := by
  unfold Cost.Stage.aloneOp
  split
  next hi =>
    split
    · exact h.point _ z
    exact assign f w.S (w.P _) h.total (h.packet _) (Cost.alone_route _ _ _)
      w.width w.scale hi w.threshold w.room z
  change f 0 = 0
  exact map_zero _

include h in
theorem dispatch {t : Cluster (n*b)} (ht : t ∈ source n b A ha) (z : ↥t → W₀) :
    f (w.dispatch ht z) = w.dispatch ht (fun i => f (z i)) := by
  rw [Cost.Stage.dispatch,Cost.Stage.dispatch]
  split
  · exact alone h _ _
  let : Nonempty ↥t := (mem_filter.mp ht).2.1.to_subtype
  exact assembly f w.S (w.P _) h.total (h.packet _) w.width w.scale w.positive
    (Cost.pieces_connected ht) w.threshold w.room _ z

theorem Commutes.branch (a : Bool → Anchor (n*b)) (e : Bool) (h : Commutes w f) :
    Commutes (Draw.stage w a e) f := ⟨h.total,h.packet,h.point⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign
end
