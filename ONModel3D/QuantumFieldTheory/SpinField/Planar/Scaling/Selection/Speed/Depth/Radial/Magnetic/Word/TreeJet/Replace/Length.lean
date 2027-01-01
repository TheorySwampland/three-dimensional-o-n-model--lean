module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Inside

/-! Extract the point count and total absolute coefficient from the same signed program budget, including the exterior inversion weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open StatisticalMechanics (move)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

open Reference Network
open Network.Flow.Mark (Book)
open Network.Diagram (Chain)
open Layout (point sensor largeWall siteAt physical)
open Magnetic.Word.Geometry (Allowed scene Accurate Spaced)
open QFTInfra.Foundation (Point radius)
open Recovery.Letter (Sensor)
open Mesh.Root.Block (width)
variable {A κ : Type} [Fintype A] {m j N L B k : ℕ}
    {K₀ : Channel (width m) A} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {R ρ : Spacing} {T ε ξ : ℝ} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {hν : IsFreeBoundaryState betaChi μ}
local notation "R₀" => sensor m N ρ j
local notation "S₀" => box (Survey.extentBox m j)
local notation "n₀" => Cut.Lattice.wall R T B (scene t) i k


open Cut (Program)
open Cut.Program (size variation)
variable {d : ℕ} {U : ℝ}

theorem budget {ι α β : Type} [Fintype ι] (v : ι → ℝ) (f : ι → Multiset α)
    (h : (Program.combine v (fun i => Program.word (β := β) (f i))).Budget d U) :
    (∀ i, (f i).card ≤ d) ∧ ∑ i, |v i| ≤ U := by
  constructor
  · intro i
    simpa +instances only [Program.combine,Program.word,size,
      Multiset.map_zero,Multiset.sum_zero,add_zero] using h.count ⟨i,()⟩
  have hv := h.signed
  unfold Program.variation at hv
  simpa +instances only [Program.combine,Program.word,Fintype.sum_sigma,
    Fintype.sum_unique,mul_one] using hv

theorem length_front (hb : (b.scheme (Contact.form t)).Bounded d U)
    (hk : k < (Contact.form t).2.2 i+1) (z : κ) :
    (∀ w : (b.inner z).support, w.val.val.length ≤ d) ∧
      ∑ w : (b.inner z).support, |b.inner z w.val| ≤ U := by
  have he := budget (β := Cut.Key (Contact.form t) κ)
    (fun w : (b.inner z).support => b.inner z w.val)
    (fun w => Cut.points i k w.val.val w.val.val.point) ((hb i k hk).inside z)
  simpa only [Cut.points_card] using he

theorem length_rear (hb : (b.scheme (Contact.form t)).Bounded d U)
    (hk : k < (Contact.form t).2.2 i+1) (z : κ) :
    (∀ w : (b.outer z).support, w.val.val.length ≤ d) ∧
      ∑ w : (b.outer z).support, |b.outer z w.val * (w.val.val.scale b.base)⁻¹| ≤ U := by
  have he := budget (β := Cut.Key (Contact.form t) κ)
    (fun w : (b.outer z).support => b.outer z w.val * (w.val.val.scale b.base)⁻¹)
    (fun w => Cut.points i k w.val.val w.val.val.outer) ((hb i k hk).outside z)
  simpa only [Cut.points_card] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
