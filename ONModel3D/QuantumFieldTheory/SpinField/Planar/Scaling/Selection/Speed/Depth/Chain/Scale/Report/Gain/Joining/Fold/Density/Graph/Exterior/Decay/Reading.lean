module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room

/-! Read an unwrapped inner template at its actual sphere, with the lattice volume and centering retained under integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

def sites (F : Frame κ) (a g : Spacing) (i : Fin F.ends.count) :
    Fin (F.ends.inner i).size → Site :=
  fun u => Collision.cell a (g.val • (F.ends.inner i).point u)

def unit (F : Frame κ) (a g : Spacing) : ℕ :=
  ⌊g.val * F.ends.unit.val / a.val⌋₊

def shell (F : Frame κ) (N : Tuning κ) (g : Spacing) (n : ℕ) : Set (Point 2) :=
  {z | (((0,g),n),z) ∈ F.beyond N id 1}

theorem measurable_shell (F : Frame κ) (N : Tuning κ) (g : Spacing) (n : ℕ) :
    MeasurableSet (shell F N g n) :=
  (measurable_const.prodMk measurable_id') (F.measurableSet_beyond N measurable_id 1)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {mark : Fin 2 → A → ℝ} {s : ℕ} {x y : X}

def response (F : Frame κ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Spacing) (i : Fin F.ends.count) (c : Site) : Direction :=
  let a := Signal.step F j
  Template.value mark U s j (V s j) x y (unit F a g) (sites F a g i) (F.ends.inner i).color c

def column (F : Frame κ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Spacing) (i : Fin F.ends.count) (k : ℕ) (z : Point 2) : ℝ :=
  let a := Signal.step F j
  (a.val^3)⁻¹ * coeff k (response F mark U V s j x y g i (address a.val 0 z))

def Bounded (l : Filter ℕ) (w : ℕ → ℝ) (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction) : Prop :=
  ∀ k : ℕ, ∃ δ > (0:ℝ), ∀ B : ℕ, ∀ᶠ D : ℕ in atTop, ∀ ε > (0:ℝ), ∀ᶠ s in l,
    let j := Meet.depth w D s
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ t : ℤ, |(t:ℝ)| ≤ B*Meet.window w s →
    ∀ n : ℕ, (n:ℝ) ≤ B*Meet.window w s → ∀ i : Fin F.ends.count, ∀ k' ≤ k,
      let f := column F mark U V s j x y (F.tone t) i k'
      let Z := shell F N (F.tone t) n
      IntegrableOn f Z ∧ (∫ z in Z, |f z|) ≤ exp (ε*j-δ*n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
