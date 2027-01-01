module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Finer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Track a central raw letter through every dilation. Its magnetic
windows stay in the actual terminal pixel, including its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open MeasureTheory Critical Reference
open scoped Classical
open QFTInfra.Foundation (Point)
open Translation.Placement (Decoder Index tests finer ancestor evaluation factor Outer)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Recovery.Strong.Magnetic (info)
open Recovery.Smooth.Exterior.Ball (values)

variable {B C : Type} [Fintype B] [Fintype C] {m n k N : ℕ} {z : Site}
    {O : Set (Point 2)} {μ : FieldLaw 2} {Z : Finset Site} {R : Reader C}
    {Δ : ℝ} {p : Decoder Index B} {d : Outer μ R k N Z}

def pixelTest (m n : ℕ) (z : Site) (i : Index) : SpinTest 2 :=
  (Dilation.pull (wide m))^[n] (Reference.translate z i.val)

def pixelCell (m n : ℕ) (z : Site) : Set (Point 2) :=
  {x | ‖(width m:ℝ)^n • x - embed z‖ ≤ 1/2}

theorem pixel_apply (m n : ℕ) (z : Site) (i : Index) (x : Point 2) :
    pixelTest m n z i x = i.val ((width m:ℝ)^n • x - embed z) := by
  induction n generalizing x with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pixelTest,Function.iterate_succ_apply',pow_succ,mul_smul]
    exact ih _

theorem pixel_record (Δ : ℝ) (m n : ℕ) (z : Site) (i : Index) (ω : Field 2) :
    ((D Δ m)^[n] ω) (Reference.translate z i.val) =
      factor Δ m ^ n * ω (pixelTest m n z i) := by
  induction n generalizing ω with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,pow_succ,mul_assoc]
    unfold pixelTest
    rw [
      Function.iterate_succ_apply']
    rfl

theorem pixel_support (m n : ℕ) (z : Site) (i : Index) :
    tsupport ⇑(pixelTest m n z i) ⊆ pixelCell m n z := by
  refine closure_minimal ?_ (isClosed_le
    (show Continuous fun x : Point 2 => ‖(width m:ℝ)^n • x - embed z‖ by fun_prop) continuous_const)
  intro x hx
  change pixelTest m n z i x ≠ 0 at hx
  rw [pixel_apply] at hx
  exact Classical.byContradiction fun h => hx (i.property.2 _ h)

theorem pixel_compact (m n : ℕ) (z : Site) (i : Index) :
    HasCompactSupport ⇑(pixelTest m n z i) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 ((1/2 + ‖embed z‖) / (width m:ℝ)^n)) ?_
  intro x hx
  have he : ‖(width m:ℝ)^n • x - embed z‖ ≤ 1/2 :=
    pixel_support m n z i (subset_tsupport _ hx)
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (by positivity),mul_comm,
    ← Real.norm_of_nonneg (pow_nonneg hw.le n),← norm_smul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)

theorem pixel_read (hz : ancestor m n z ∈ box N) (h : pixelCell m n z ⊆ O) (b : B) :
    Measurable[info O] fun ω => ((finer Δ m n d p).read ω z).mass b := by
  let : MeasurableSpace (Field 2) := info O
  have hn : ¬ (ancestor m n z ∈ Z ∧ ancestor m n z ∉ box N) := fun h => h.2 hz
  simp only [finer,dite_eq_right hn]
  refine (p.measurable b).comp (show Measurable (fun ω : Field 2 =>
    values tests (((D Δ m)^[n] ω).comp (Reference.translate z))) from ?_)
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun ω : Field 2 => ((D Δ m)^[n] ω) (Reference.translate z i.val))
  simp only [pixel_record]
  exact measurable_const.mul (Recovery.Strong.Magnetic.evaluate (pixel_compact m n z i)
    ((pixel_support m n z i).trans h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
