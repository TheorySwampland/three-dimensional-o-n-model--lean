module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Sum
import Mathlib.Tactic.Ring

/-! Read the difference between the derivative of the normalized potential and the marked column on one actual tape. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset UniqueCFT.Report Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central)
open Actual.Update.Power (extensive centralMap extract)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m s n N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {q z : Letters A} {r : Route A (Word A m)}
    {L : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    (t : Track A r L b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

local notation "ρ" => tape (blockTable q hq m N) L
local notation "π₀" => terminal (b ∘ Prod.snd (α := Word A m))
local notation "τ" => (Update.Fibre.fine (A := A) (m := m) (U := U) (s := N))

def defect (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (N n : ℕ) (H V : Layers A) :=
  extract (n+2) 1 (fun t : ℝ => Update.potential hc hq N (n+1) (H + t • V)) -
    mixed hc hq N (n+1) H V

include t hr in
theorem mixed_read (x : Word (Word A m × U) N) (H V : Layers A) (d : ℕ) :
    Update.Fibre.response ρ π₀ d (energy H (combine N m) ∘ τ) (central m N V ∘ τ) x =
      mixed hc hq N d H V (π₀ x) := by
  erw [Update.Fibre.transport (Update.Fibre.read t hr hq x)]
  exact (Meet.Coefficient.backward_apply _ _ _ _ _ _).symm

include t hr in
set_option maxHeartbeats 1050000 in
theorem defect_read (x : Word (Word A m × U) N) (H V : Layers A) (n : ℕ) :
    defect hc hq N n H V (π₀ x) =
      fraction n * difference ρ (energy H (combine N m) ∘ τ) (energy V (combine N m) ∘ τ)
        (central m N H ∘ τ) π₀ (central m N V ∘ τ) n x := by
  let f (t : ℝ) := Update.potential hc hq N (n+1) (H + t • V) (π₀ x)
  have h₀ : HasDerivAt f (extract (n+2) 1 f) 0 :=
    tangent ((Update.Power.potential_form hc hq N (n+1)).map (LinearMap.proj (π₀ x)))
      le_rfl H V
  let ef := extensive A (combine N m)
  let cf := centralMap A m N
  have he (t : ℝ) : ef (H + t • V) ∘ τ = ef H ∘ τ + t • (ef V ∘ τ) := by
    rw [map_add,map_smul]
    rfl
  have hv (t : ℝ) : cf (H + t • V) ∘ τ = cf H ∘ τ + t • (cf V ∘ τ) := by
    rw [map_add,map_smul]
    rfl
  have ha := discrepancy ρ (ef H ∘ τ) (ef V ∘ τ) (cf H ∘ τ) π₀ (cf V ∘ τ) x n
  have hF : (fun t : ℝ => (((n+1:ℕ):ℝ)+1)⁻¹ * Update.Fibre.response ρ π₀ (n+1)
      (ef H ∘ τ + t • (ef V ∘ τ)) (cf H ∘ τ + t • (cf V ∘ τ)) x) = f := by
    funext a
    rw [← he,← hv]
    exact Update.Fibre.potential t hr hq x _ _
  rw [hF] at ha
  have hv₀ := h₀.unique ha
  have hm := mixed_read t hr hq x H V (n+1)
  rw [defect,Pi.sub_apply,← hm]
  refine (congrArg (fun a => a - Update.Fibre.response ρ π₀ (n+1) (ef H ∘ τ)
    (cf V ∘ τ) x) ?_).trans (add_sub_cancel_left ..)
  refine Eq.trans ?_ hv₀
  simp only [extract,Finset.sum_apply,Pi.smul_apply,f]

include t hr in
set_option maxHeartbeats 1100000 in
theorem defect_tape (hs : Image ρ (table z hz (box N)) π₀) (H V : Layers A) (n : ℕ) :
    (Hilbert.tests z).expand (box N) (defect hc hq N n H V) =
      fraction n • predictor ρ (b ∘ Prod.snd) hz
        (difference ρ (energy H (combine N m) ∘ τ) (energy V (combine N m) ∘ τ)
          (central m N H ∘ τ) π₀ (central m N V ∘ τ) n) := by
  rw [← hs.prediction_smul,predictor]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨x,rfl⟩ := hs.surj y
  rw [← hs.expect,expect_known,Pi.smul_apply,smul_eq_mul]
  · exact defect_read t hr hq x H V n
  intro x y h
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    ← defect_read t hr hq,← defect_read t hr hq,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
