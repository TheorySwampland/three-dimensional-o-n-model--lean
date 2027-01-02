module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Table
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Against a fixed exterior the genuine source at a parent is the sum
of its children. Each input test is free to use its own representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

open Spherical.Projection
open Spherical.Projection.Registration
open Network.Flow.Mark (moment word)
open Letter.Period.Magnetic.Short (locations)
open Letter.Period.Magnetic.Short.Free (join_location)

variable {O : Graph} {r' : ℝ} {i : Fin 2} {y : Point 2}

open Pressure.Convolution (lift project read Carried)
open Pressure.Convolution.Raw (Priced)
open Spherical.Projection.Unroll.Witness (Silent joined)
open Letter.Period.Magnetic (N)
open Atlas (Cell)
variable {j : Cell n} {D : ℝ}
local notation "σ" => (1/(n:ℝ))

open MeasureTheory Filter
open Atlas.Cell (child Digit)
variable {b₀ : ℕ} {f : SpinTest 2} {M p}
local notation "ρ" => (1/((n*b₀:ℕ):ℝ))

omit [Fintype κ] in
theorem remote (hn : 0 < n) (hb : 2 ≤ b₀) (hM : 5 ≤ M.radius)
    (hf : far M j O) (ho : Patch.Cut.Packed M O) (v : Digit b₀) :
    far M (child j v) O ∧ Unroll.Remote M n (child j v).center O := by
  have ht (k) : M.radius*(σ/2) + M.guard*O.finalScale F.ratio.val k <
      dist (O.point k) (child j v).center := by
    have hz := Cell.parent_dist (show 0 < b₀ by omega) (child j v)
    rw [Cell.parent_child,show 2/(n:ℝ) = 2 * (1/(n:ℝ)) by ring] at hz
    have hs : 0 < σ := by positivity
    linarith only [hf k,hz,dist_triangle (O.point k) (child j v).center j.center,
      mul_le_mul_of_nonneg_right hM hs.le,hs]
  refine ⟨fun k => lt_of_le_of_lt (add_le_add ?_ le_rfl) (ht k),ho,ht⟩
  exact mul_le_mul_of_nonneg_left (Division.half hn hb) M.radius_pos.le

variable {L : Table.Map Graph}
    {R : Digit b₀ → Table.Map Graph}
    (a : Division (n*b₀)) (h : Admissible M (1/(n:ℝ)) p.δ)
    (h' : Admissible M (1/((n*b₀:ℕ):ℝ)) p.δ)

include h h' in
theorem moved_amount (hn : 0 < n) (hb : 2 ≤ b₀) (hM : 5 ≤ M.radius)
    (hr : M.radius*σ ≤ 1) (ht : Fit F) (hp : Plain O.word) (ho : Patch.Cut.Packed M O)
    (hf : far M j O) (hL : Reads M p j O L)
    (hR : ∀ w, Reads M p (child j w) O (R w))
    (f : SpinTest 2) (i : Fin 2) (x : Point 2) (w : Digit b₀) :
    (a.part (child j w)).w x * source p.δ (tick M σ) f i x * M.price σ (one M σ i x) *
      L (one M σ i x) =
    (a.part (child j w)).weightAt M p.δ f i x * R w (one M ρ i x) := by
  let d := a.part (child j w)
  by_cases hx : d.w x = 0
  · change d.w x * _ * _ * _ = d.weightAt _ _ _ _ _ * _
    simp only [Disk.weightAt,Disk.amount,hx,zero_mul]
  have h₁ := single_valid hM h.pos h.upper i (a.near hn hb j w x hx)
  have h₂ := single_valid hM h'.pos h'.upper i (d.near x hx)
  have hb' := (remote hn hb hM hf ho w).1
  have hu : M.radius*ρ ≤ 1 := by
    have ht' := mul_le_mul_of_nonneg_left (Division.half hn hb) M.radius_pos.le
    linarith only [ht',hr]
  have he := paid M p ht hp (joined hr ho hf h₁) (joined hu ho hb' h₂)
  rw [← hL _ h₁,← hR w _ h₂,Model.raw,Model.raw,map_smul,map_smul,_root_.smul_apply,
    _root_.smul_apply,smul_eq_mul,smul_eq_mul,N.eval_dirac,N.eval_dirac] at he
  unfold Disk.weightAt Disk.amount source
  linear_combination (a.part (child j w)).w x * f x i * he

theorem regroup (hn : 0 < n) (hb : 2 ≤ b₀) (hM : 5 ≤ M.radius)
    (hr : M.radius*σ ≤ 1) (ht : Fit F) (hp : Plain O.word) (ho : Patch.Cut.Packed M O)
    (hf : far M j O) (hL : Reads M p j O L)
    (hR : ∀ w, Reads M p (child j w) O (R w)) (f : SpinTest 2) :
    N.eval _ (((a.up hn hb).part j).packet h f) L =
      ∑ w, N.eval _ ((a.part (child j w)).packet h' f) (R w) := by
  simp only [Disk.packet_apply,map_sum,_root_.sum_apply]
  rw [Finset.sum_comm (s := univ (α := Digit b₀))]
  refine sum_congr rfl fun i _ => ?_
  simp only [Disk.channel_eval]
  rw [← integral_finsetSum _ (fun w _ => (a.part (child j w)).paired h' f i (R w))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∑ w : Digit b₀, (a.part (child j w)).w x) * _ * _ * _ = _
  rw [sum_mul,sum_mul,sum_mul]
  exact sum_congr rfl fun w _ => moved_amount a h h' hn hb hM hr ht hp ho hf hL hR f i x w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
