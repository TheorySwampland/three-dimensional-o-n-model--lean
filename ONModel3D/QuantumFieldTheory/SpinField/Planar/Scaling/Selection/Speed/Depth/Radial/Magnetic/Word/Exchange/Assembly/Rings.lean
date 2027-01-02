module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate

/-! Each matched atom has three ring records on the same fine cylinder. Only the joint law of the disjoint outer records enters the product bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis Index)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Layout (diameter)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j B k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ R : Spacing} {α : ℝ} {a a' : Signal.Mark}
    {w w' : List Signal.Mark}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}

local notation "J" => (j+1)
local notation "S" => box (extentBox m J)
local notation "W" => marks b t j u
local notation "W'" => marks b t J u

variable {e : Index w ≃ Index w'} {Q : Model (StateSpace A m J)} {r δ τ : ℝ}
local notation "Y" => Entry.thin m g j
local notation "Y'" => Entry.thin m g J
local notation "B₀" => Layout.budget m 1

namespace Alignment
variable (z : Alignment K g j ρ a a')

abbrev young : Kernel (StateSpace A m J) (Output A (Y' a')) :=
  sample K (Y' a') z.raised.fine.single.within

abbrev old : Kernel (StateSpace A m J) (Output A (Y a)) :=
  sample K (Lift.deeper (Y a)) z.raised.coarse.single.within

abbrev outer (hc : Meet.Mixing.Interior K) :
    Kernel (StateSpace A m J) (Expense.Report A m J (diameter ρ a') a'.1) :=
  z.raised.place.read hc

end Alignment

def ringAt (m j : ℕ) (ρ : Spacing) (w w' : List Signal.Mark) (e : Index w ≃ Index w') (i : Index w) :=
  Layout.report m j (diameter ρ (w'.get (e i))) (w'.get (e i)).1

variable (h : Arrangement K g j ρ w w' e)
include h

theorem Arrangement.family (hc : Meet.Mixing.Interior K) :
    Entry.Family K J (Entry.cost 1 J) S Set.univ (ringAt m J ρ w w' e) := by
  refine ⟨fun i => ((h.point i).raised.place.packet hc).mono (Set.subset_univ _) le_rfl,?_⟩
  intro i v he
  exact Finset.disjoint_coe.mp ((h.separate he).mono
    ((h.point i).raised.place.packet hc).localize
    ((h.point v).raised.place.packet hc).localize)

theorem Arrangement.sensed [Nonempty A] (hc : Meet.Mixing.Interior K)
    (hr : Expense.Record K g j w) :
    Survey.Sensed K (J^B₀) J (h.family hc).read.prob := by
  have ht : Fintype.card (Index w) ≤ J := by
    simpa only [Index,Fintype.card_fin] using hr.parcel.count.trans (Nat.le_succ j)
  exact Entry.family_sensed (N := 1) (B := B₀) le_rfl (hr.large.trans (Nat.le_succ _))
    (h.family hc) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
