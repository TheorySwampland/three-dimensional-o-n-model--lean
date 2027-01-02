module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Leg

/-! Package each terminal signal together with its own placed ring. The raw and forecast readouts retain exactly the same underlying spin and mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}

open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
variable {α C : Type} [Fintype α] [Fintype C] {z : α → ↥S} {f : α → A → Direction}
    {m N B₀ j n b b' : ℕ} {K : Channel (width m) A}
    {Z : Kernel (↥S → A) C} {W' : Set Site}

variable {D F G H L R σ : ℝ} {X Y' : ι → (↥S → A) → Direction}
    {h : Entry.Ring} {d : ι → Set Site}

structure Observation (K : Channel (width m) A) (N j k : ℕ) (Q : Model (↥S → A))
    (D H : ℝ) (W : Set Site) (X Y : (↥S → A) → Direction) where
  ring : Entry.Ring
  sensor : Entry.Single K j (Entry.cost N j) S W ring
  site : ↥S
  mark : A → Direction
  forecast : Entry.Output A ring → Direction
  law : Relay.Positive.Leg Q (Entry.sample K ring sensor.within) (Expense.pointKernel A site)
    W k 1 (exp (H*j)) (exp (-D*j)) mark forecast
  old : report (Expense.pointKernel A site) mark = X
  actual : report (Entry.sample K ring sensor.within) forecast = Y

variable (o : ∀ i, Observation K N j k Q D H (d i) (X i) (Y' i))

theorem family (hd : Pairwise fun i l => Disjoint (d i) (d l)) :
    Entry.Family K j (Entry.cost N j) S (⋃ i, d i) (fun i => (o i).ring) where
  item i := (o i).sensor.mono (Set.subset_iUnion _ i) le_rfl
  apart _ _ he := Finset.disjoint_coe.mp ((hd he).mono
    (o _).sensor.localize (o _).sensor.localize)

theorem localized (i : ι) : Located
    (Entry.sample K (o i).ring (o i).sensor.within) (d i) :=
  fun _ _ h => (o i).sensor.bundle.reads h

include o in
theorem bounded (i : ι) : Guard k 1 (d i) (Y' i) (exp (H*j)) := by
  rw [← (o i).actual]
  exact (localized o i).guard _ (Real.exp_pos _).le (o i).law.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
