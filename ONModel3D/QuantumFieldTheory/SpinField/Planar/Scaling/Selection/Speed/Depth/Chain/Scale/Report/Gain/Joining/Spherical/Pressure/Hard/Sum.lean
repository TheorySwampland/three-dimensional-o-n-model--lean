module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Weigh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Factorial
import Mathlib.Tactic.Linarith

/-! The ordered integral over all allowed windows equals the finite sum
of real singleton activities in the same algebra as the measured board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow Filter MeasureTheory
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open QFTInfra.Foundation (Point Config)
open Pressure.Convolution (read lift project Symmetric inventory)
open Atlas (Cell Resolution embed embed_norm)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} (M : Model F) {n m : ℕ} {r A : ℝ}
    (c : Fin n → Fin 2) (x : Config 2 n)
    (s : Resolution) (l : ℕ) (e : Fin n → Cell (s.width l))

local notation "σ" => (1/(s.width l:ℝ))
local notation "τ" => (1/(m:ℝ))
local notation "y" => (legs c x (fun _ => tick M σ))

set_option maxHeartbeats 620000

open Pressure.Convolution.Raw (Priced)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
variable [Fintype κ] {o : F.Tables} {t : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C C' B Δ : ℝ} {p : Grade.Raw t book η C C' Δ}
    (u : Priced p M (Cell.center (n := m)) (1/(m:ℝ)) univ B)
    (h : Admissible M (1/(s.width l:ℝ)) p.δ) (f : SpinTest 2)
    (hT : Symmetric M (1/(m:ℝ)) u.table)

local notation "W" => Division.part (partition s l)
local notation "φ" => read M τ u.table hT
local notation "v" => lift M h.pos τ
local notation "Y" => fun i => Disk.channel ((W) (e i)) h f (c i)
local notation "F₁" => fun i x => Disk.amount ((W) (e i)) M p.δ f (c i) x •
  M.raw σ (one M σ (c i) x)

variable (hm : 0 < m) (hm' : m ≤ s.width l) (hM : 5 ≤ M.radius)
    (hA : 16 ≤ A) (hf : Fit F)
local notation "Z" => fun j => (v) (Disk.packet ((W) j) h f)

theorem masked_window {G : Config 2 n → ℝ} (hi : Integrable G) (A : ℝ) :
    (∫ x, mask s l A x * G x) =
      ∑ e : Fin n → Cell (s.width l), if Separated A e then
        ∫ x, singleWeight s l e x * G x else 0 := by
  let H (e : Fin n → Cell (s.width l)) (x : Config 2 n) :=
    if Separated A e then singleWeight s l e x * G x else 0
  have hh (e) : Integrable (H e) := by
    by_cases he : Separated A e
    · simp only [H,ite_eq_left he]
      exact hi.norm.mono' ((singleWeight_measurable s l e).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) (.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (singleWeight_le s l e x))
    simp only [H,ite_eq_right he]
    exact integrable_zero _ _ _
  have hw (x : Config 2 n) : mask s l A x * G x = ∑ e, H e x := by
    rw [mask,sum_mul]
    refine sum_congr rfl fun e _ => ?_
    unfold H
    split <;> first | rfl | exact zero_mul _
  simp_rw [hw]
  rw [integral_finsetSum _ (fun e _ => hh e)]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : Separated A e
  · simp only [H,ite_eq_left he]
  simp only [H,ite_eq_right he,MeasureTheory.integral_zero]

theorem colored :
    (φ) (∏ i, (Z) (e i)) =
      ∑ c : Fin n → Fin 2, (φ) (∏ i, (v) (Disk.channel ((W) (e i)) h f (c i))) := by
  simp only [Disk.packet_apply,map_sum]
  rw [Fintype.prod_sum,map_sum]

include hm hm' hM hA hf in
theorem coefficient_sum (hi : ∀ c : Fin n → Fin 2, Integrable (Moment.density p.K (fun _ => f) c)) :
    masked s l A p.K f n = ∑ e : Fin n → Cell (s.width l), assignment A (φ) (Z) e := by
  rw [masked]
  simp_rw [masked_window s l (hi _) A]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : Separated A e
  · simp only [assignment,ite_eq_left he,colored M s l e u h f hT]
    exact sum_congr rfl fun c _ => (integrate_one M c s l e u h f hT hm hm' hM hA he hf
      (hi c)).symm
  simp only [assignment,ite_eq_right he,sum_const_zero]

include hm hm' hM hA hf in
theorem exact_sum (ha : 0 ≤ A)
    (hi : ∀ n, ∀ c : Fin n → Fin 2, Integrable (Moment.density p.K (fun _ => f) c)) :
    polynomial s l A p.K f =
      ∑ t ∈ univ.powerset, (φ) (Grid.Reading.isolate (Geometry.contact _ A ha) (Z) t) := by
  rw [← series_of_orders ha (φ) (Z),polynomial]
  exact tsum_congr fun n => congrArg ((n.factorial:ℝ)⁻¹ * ·)
    (coefficient_sum M s l u h f hT hm hm' hM hA hf (hi n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
