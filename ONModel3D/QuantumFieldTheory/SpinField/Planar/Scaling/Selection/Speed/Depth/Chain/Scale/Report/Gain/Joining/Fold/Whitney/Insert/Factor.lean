module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Local

/-! Keep the measured inverse factors at the original visit. Only the bare insertion and the derivative pass through the lower coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Lag (sites core product)
open Lag.Panel (localWords field)
open Actual.Ancestor.Insert (pair)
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
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "G₀" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "W₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (G₀ t)

variable (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A)))
    (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)

local notation "T₀" => Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => move (-(j:ℤ)) s

theorem factor (hR : R s 0 = 0) (h : Lag.Panel.Same T₀ U (W₀ t₀) s j) (x y : X) :
    Lag.inserted d R U mark s j u x y =
      Lag.pull B.toBasis T₀ (raw d mark u t₀ j) x y * Lag.normalize mark U s j u x := by
  have hz : T₀ 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (R s 0 v (-(j:ℤ))).1 = 0
    rw [hR]
    rfl
  refine (Lag.Panel.inserted_local d R U mark s j u ((Q₀) t₀).law (G₀ t₀) hR h x y).trans ?_
  simp only [Lag.pull,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := raw d mark u t₀ j i
  let g := Lag.normalize mark (W₀ t₀) s j u
  change Lag.replace T₀ (fun z => f z * g z) x * _ =
    Lag.replace T₀ f x * _ * Lag.normalize mark U s j u x
  have hf : Arm.Graded f := graded d mark u t₀ j i
  have hg : Arm.Graded g := Lag.normalize_graded _ _ _ _ _
  have he : Lag.replace T₀ g x = Lag.normalize mark U s j u x := h.normalize hz mark u x
  rw [Lag.replace_mul hz hf hg,he,mul_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
