module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Split

/-! At every level subtract the same scalar correction against
the centered probability row. Its projected update differs from
the next projected row by a single parent projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (combine one child)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed (Observable shift_dependsOn)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {c : Spacing} {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L m n : ℕ} {b : Law A} {e : Tag.Gain} {freq : ℝ}
open Gain.Private (wall output corrected)
open Gain (stages)

variable (P : Sensor (A × Tag.Bits) 0 L)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (V : Ω → Site → A × Tag.Bits → ℝ) (B : ℕ → Observable)

def velocity (n : ℕ) (σ : Ω) := Flow.drive K (P.read σ) (V σ) n

def adjusted (n : ℕ) :=
  corrected (fun σ => (stages P m K n).read σ 0) (fun σ => velocity P K V n σ 0) (B n)

def current (n : ℕ) := wall (radius m L n) (adjusted P K V B n)

def forcing (n : ℕ) (σ : Ω) (a : A × Tag.Bits) :=
  remainder K (stages P m K n) (velocity P K V n) (adjusted P K V B n) σ a -
    B (n+1) σ * (((stages P m K (n+1)).read σ 0).mass a -
      (Fintype.card (A × Tag.Bits):ℝ)⁻¹)

theorem velocity_continuous
    (hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a)
    (hv : ∀ i a, Continuous fun σ => V σ i a) (n : ℕ) (i : Site) (a : A × Tag.Bits) :
    Continuous (fun σ => velocity P K V n σ i a) :=
  continuous_iff_continuousAt.mpr fun σ =>
    Flow.drive_continuous K (P := P.read) (V := V) (x := σ)
      (fun j b => (hp j b).continuousAt) (fun j b => (hv j b).continuousAt) n i a

theorem velocity_succ (n : ℕ) (σ : Ω) (a : A × Tag.Bits) :
    velocity P K V (n+1) σ 0 a =
      Gain.Private.differential (Noise.laws (stages P m K n) m 0 σ)
        (fun j => velocity P K V n σ (Tree.child m 0 j)) (fun y => (K 0 y).mass a) := by
  unfold Noise.laws
  simp only [velocity,Flow.drive,stages_read]

theorem adjusted_sub (n : ℕ) :
    adjusted P K V B (n+1) - output m K (stages P m K n) (adjusted P K V B n) =
      forcing P K V B n := by
  funext σ a
  change (velocity P K V (n+1) σ 0 a -
    B (n+1) σ * (((stages P m K (n+1)).read σ 0).mass a -
      (Fintype.card (A × Tag.Bits):ℝ)⁻¹)) -
        output m K (stages P m K n) (adjusted P K V B n) σ a = _
  rw [sub_right_comm,velocity_succ,remainder_eq]
  rfl

theorem radius_pos (hl : 1 ≤ L) (m n : ℕ) : 1 ≤ radius m L n := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    rw [radius,combine]
    exact ih.trans (Nat.le_add_left _ _)

theorem current_step (hl : 1 ≤ L) (hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a)
    (n : ℕ)
    (hu : ∀ a, Continuous fun σ => adjusted P K V B n σ a)
    (hw : ∀ a, Continuous fun σ => adjusted P K V B (n+1) σ a) :
    current P K V B (n+1) - Gain.advance m K (stages P m K n) (current P K V B n) =
      wall (radius m L (n+1)) (forcing P K V B n) := by
  have hq := Gain.stages_continuous P m K hp n
  rw [current,current,exchange K (radius_pos hl m n) hq hu]
  unfold Gain.advance
  rw [radius,wall_sub _ hw (Gain.Private.output_continuous K hq hu),adjusted_sub]

theorem tangent_wall {l : ℕ} {U : Ω → A × Tag.Bits → ℝ}
    (hl : 1 ≤ l) (hu : Gain.Tangent l U) : Gain.Tangent l (wall l U) :=
  ⟨Gain.Private.wall_continuous hu.continuous,Gain.Private.wall_support hl hu.continuous hu.support,
    Gain.Private.wall_zero hu.continuous hu.zero,hu.color.wall hu.continuous _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
