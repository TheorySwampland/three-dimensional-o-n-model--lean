module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Linearity

/-! Express a genuine insertion as one differentiated pullback of a local signed panel. Holding the local time fixed leaves only the cutoff and the locations to compare. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : ℤ → Reference.Expansion ℕ A X) (mark : Fin 2 → A → ℝ) (s j : ℕ)

    (u : List Signal.Mark)

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def field (t j : ℕ) (a : Recovery.Letter.Word A (j^2)) (i : I) (x : X) : Direction :=
  PowerSeries.mk fun n =>
    Potential.Center.observe (positive (p.lower t (p.R t)) hκ) (j^2)
      (d.field t x n (p.R t) (B i)) a

omit [FiniteDimensional ℝ X] in
theorem field_eq (a : Recovery.Letter.Word A (j^2)) :
    field d (move (-(j:ℤ)) s) j a = fieldSeries d s j a := rfl

theorem field_graded (t j : ℕ) (a : Recovery.Letter.Word A (j^2)) (i : I) :
    Arm.Graded (field d t j a i) := by
  intro n
  have hf := ((d.grade t n (p.R t) (B i)).1.map
    ((LinearMap.proj a).comp (Potential.Center.observe
      (positive (p.lower t (p.R t)) hκ) (j^2)))).scalar (Arm.sample X n)
  obtain ⟨L,hL⟩ := hf
  refine ⟨L,fun x => ?_⟩
  rw [field,coeff_mk,hL]
  rfl

variable {B₀ : Meet.Reading.Tests A E} (q : E →L[ℝ] ℝ) (F : Row B₀ X)

def localRow (t j : ℕ) (i : I) (x : X) : Direction :=
  Lag.signed mark (localWords q F) 0 j u x (fun a => field d t j a i x)

local notation "T" => Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => move (-(j:ℤ)) s

theorem inserted_local (hR : R s 0 = 0) (h : Same T U (localWords q F) s j) (x y : X) :
    inserted d R U mark s j u x y =
      Lag.pull B.toBasis T (localRow d mark u q F t₀ j) x y := by
  have hz : T 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (R s 0 v (-(j:ℤ))).1 = 0
    rw [hR]
    rfl
  exact (h.pull B.toBasis mark u hz (fun i z a => field d t₀ j a i z)
    (fun _ _ => field_graded _ _ _ _ _) x y).symm

theorem inserted_chain (hR : R s 0 = 0) (h : Same T U (localWords q F) s j)
    {C : FormalMultilinearSeries ℝ X X} (hC : C 0 = 0) (x y : X) :
    Lag.pull B.toBasis C (fun i z => inserted d R U mark s j u z (B i)) x y =
      Lag.pull B.toBasis ((T).comp C) (localRow d mark u q F t₀ j) x y := by
  have hz : T 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (R s 0 v (-(j:ℤ))).1 = 0
    rw [hR]
    rfl
  exact h.chain B.toBasis mark u hz (fun i z a => field d t₀ j a i z)
    (fun _ _ => field_graded _ _ _ _ _) hC x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
