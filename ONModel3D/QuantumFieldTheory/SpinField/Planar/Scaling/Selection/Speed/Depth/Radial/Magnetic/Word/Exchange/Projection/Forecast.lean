module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same normalized forecast is a weak replacement against every exterior experiment and a strong approximation on its own record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection

open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox ring thickness)
open Expense (Position StateSpace)
open Layout (budget outer inner)
open Wedge (tolerance Matches)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [Nonempty A]
    {m g j d t H k : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p u x : Site}
    {P : Kernel (StateSpace A m j) I} {V : Kernel (StateSpace A m j) J}
    {Q : Model (StateSpace A m j)}
    {r s δ η M B E τ : ℝ}
local notation "S" => box (extentBox m j)
local notation "B₀" => budget m 1
local notation "R" => (t,ring u H)
local notation "O" => (Layout.outer m j d p : Set Site)
local notation "D" => (Layout.inner m j d p : Set Site)

open Expense (Forecast)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
variable {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {L : ℕ} {σ α ε Z G ξ : ℝ} {z : Position m j d p}
    {f : Fin 2 → I → Direction} {b : Fin 2 → Expense.Report A m j d p → Direction}
    {c : Direction}
local notation "Y" => z.read hc

omit [Nonempty A] in
theorem report_scaled {Ω : Type} (P : Kernel Ω I) (f : I → Direction) (c : Direction) :
    (fun _ => c)*report P f = report P (Axis.scaled f c) := by
  funext w
  rw [Pi.mul_apply,Axis.report_scaled,mul_comm]

theorem replacement (a : Forecast z hc β Q k r ξ P f b G 1) (hξ : 0 ≤ ξ)
    (hp : P.Uses O) (hZ : 0 ≤ Z) (hG : 0 ≤ G)
    (hf : ∀ i o, testNorm k r (f i o) ≤ Z) (i : Fin 2) :
    TreeJet.Pair Q k r O (report P (f i)) (report Y (b i)) (max Z G) ξ := by
  refine ⟨(Located.guard hp _ hZ (hf i)).mono (Set.Subset.refl _) (le_max_left ..),
    (Located.guard (z.packet hc).uses _ hG (a.bound i)).mono (Set.Subset.refl _)
      (le_max_right ..),hξ,?_⟩
  intro V F R₀ hv hF
  obtain ⟨x⟩ : Nonempty A := inferInstance
  have hv' : (Kernel.reveal (restrictTo («S» := box (extentBox m j)) x V)).Uses Oᶜ := reveal_outside x hv
  have ht := a.test hv' F hF.nonneg hF.bound i
  rwa [report_exterior x hF.region,mul_one] at ht

theorem arm (a : Forecast z hc β Q k r ξ P f b G 1) (hξ : 0 ≤ ξ)
    (hp : P.Uses O) (hZ : 0 ≤ Z) (hG : 0 ≤ G)
    (hf : ∀ i o, testNorm k r (f i o) ≤ Z)
    (hs : 0 ≤ s) (hr : s ≤ r)
    (hM : testNorm k r c * Z ≤ M) (hB : testNorm k r c * G ≤ B)
    (hb : B ≤ M) (he : testNorm k r c * ξ ≤ η)
    (hE : ((k:ℝ)+1)*η ≤ E) (i : Fin 2) :
    Arm Q Y O k r s M B η E (report P (Axis.scaled (f i) c)) (Axis.scaled (b i) c) := by
  have hu := (replacement a hξ hp hZ hG hf i).scale c
  rw [report_scaled,report_scaled] at hu
  refine ⟨hu.mono (Set.Subset.refl _) ?_ he,Axis.bound (a.bound i) hB,?_⟩
  · rcases le_total Z G with h|h
    · rw [max_eq_right h]; exact hB.trans hb
    rw [max_eq_left h]; exact hM
  have hv := smaller hs hr (Axis.own (Wedge.own_record a i) c)
  intro g hg
  refine (hv g hg).trans (le_trans ?_ hE)
  rw [mul_one,mul_comm ξ]
  exact mul_le_mul_of_nonneg_left he (by positivity)

omit [Nonempty A] in
theorem scaled_area {T : Kernel (StateSpace A m j) J} {f g : J → Direction}
    {x y : Direction} {U : ℝ}
    (hx : testNorm k r x * U ≤ M) (hy : testNorm k r y * U ≤ M)
    (hU : 0 ≤ U) (hσ : 0 ≤ σ) (ha : Wedge.area Q T k r f g ≤ σ*U^2) :
    Wedge.area Q T k r (Axis.scaled f x) (Axis.scaled g y) ≤ σ*M^2 := by
  refine (Axis.area Q T k r f g x y).trans ((mul_le_mul_of_nonneg_left ha
    (mul_nonneg (apply_nonneg ..) (apply_nonneg ..))).trans ?_)
  have hM := (mul_nonneg (apply_nonneg ..) hU).trans hx
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy (mul_nonneg (apply_nonneg ..) hU) hM) hσ |>.trans_eq ?_)
  · ring
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
