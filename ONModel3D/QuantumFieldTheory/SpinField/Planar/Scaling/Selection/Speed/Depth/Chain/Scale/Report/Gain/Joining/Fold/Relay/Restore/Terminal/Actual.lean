module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Result

/-! Use the uniquely located template point to identify both estimates with the assignment already used throughout the real calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 2000000

open Critical MeasureTheory NonGaussian Filter Finset
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open Recovery.Layer.Band.Tree (combine one)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (Kernel Model Measured)
open Layout (Readout level wall mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {A κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ψ : RealTest} {e : Tag.Gain} {ξ δ ε D β ζ η C : ℝ}
    {m N j B n i L : ℕ} {p : Site} {R ρ r : Spacing}
    {K : Channel (width m) (A × Tag.Bits)} {F : Flow.Frame κ} {b : Book κ}
    {P : Sensor (A × Tag.Bits) 0 L} {P' : Sensor (A × Tag.Bits) 0 (combine m L)}
    {Q : Model (↥(Layout.domain m j) → A × Tag.Bits)}
    {u₁ u₀ : Letters (A × Tag.Bits)}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {a : Tariff hν ψ e ξ δ ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "lab" => fun c (z : A × Tag.Bits) => ζ * Tag.mark c z

def ReadsBoth {I : Type} [Fintype I] [MeasurableSpace I] {K : Channel (width m) I}
    (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (P : Sensor I 0 L) (Q : Model (↥(Layout.domain m j) → I))
    (f : Fin 2 → I → ℝ) (u₁ u₀ : Letters I) (g : Readout I ℝ m N j ρ) (D η : ℝ) :=
  ∀ {x : Point 2} (hx : radius x ≤ 4), x ∈ positions b → ∀ k : Fin 2,
    Both (h.plan.zone i hi) h.interior hp hx P Q f u₁ u₀
      (Layout.site L p R (wall L B R r i) x) k (g (mark p b.unit v x k)) D η

theorem actual (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (hp : ‖p‖ ≤ width m) (hL : (B:ℝ)^n ≤ R.val*width L)
    (hs : Separate b j) (hr : Ready hν h.interior P N j ρ D η)
    (hl : a.L₀ ≤ L) (ha : a.Late m j b.unit)
    (he : P' = (one P m (Meet.Terminal.rule h.interior)).output)
    (hP : Exchange.Reads ν ψ e ξ δ γ P u₁) (hP' : Exchange.Reads ν ψ e ξ δ γ P' u₀)
    (hq : Measured P ν Q) (hζ : 0 < ζ) :
    ReadsBoth h hi hp P Q lab u₁ u₀ (assign hν K P N j ρ D b p v T)
      a.B (a.total D * (v).val^(-a.β)) := by
  intro x hx hm k
  have hz := h.plan.zone i hi
  have he₀ : TreeJet.Entry.support K (TreeJet.Layout.sensor m N ρ j (mark p b.unit v x k)) ⊆
      Layout.domain m j := ((hz.foot hx).sensor h.interior).within
  have hf := (leg (a := mark p b.unit v x k) hr (hz.foot hx) he₀
    (h.plan.site_error hi hL hx) (h.plan.unit_error hi hL x k)).1
  have hu : (mark p b.unit v x k).1 = point p v x := rfl
  rw [assign,dite_eq_left he₀]
  dsimp only
  rw [hu,locate hs hz hm,ite_eq_left hf]
  exact dual ha hr hq hz hp hx (h.plan.site_error hi hL hx)
    (h.plan.unit_error hi hL x k) hl he hP hP' hζ k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
