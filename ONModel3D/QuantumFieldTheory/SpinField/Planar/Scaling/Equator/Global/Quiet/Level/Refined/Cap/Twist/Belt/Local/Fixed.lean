module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Atom

/-! Stability on a single grid uses inclusion of the active annulus only. Every conditional cut in the restricted domain is supported there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

variable [TopologicalSpace.SeparableSpace H]

theorem fixed (m : State G y s) (hr : Read.Dyadic.Regional G)
    (h : Stream B G.vacuum X x C) (hΩ : ‖G.vacuum‖ = 1)
    (hi : W T ≤ B) (hB : ∀ p ∈ T, W (ball p (2*(a/8))) ≤ B)
    (w : Measurement W x G.vacuum u a E T D f)
    {l : ℕ → Finset (Finset ι) → ℝ}
    (w' : ∀ n, Measurement W (X n) G.vacuum u a E T D (l n)) :
    Tendsto (fun n => Window.read u a E D (l n)) atTop (𝓝 (Window.read u a E D f)) := by
  have hd : Valuation.Separation (wide u a D) (fun _ _ => False) :=
    ⟨fun h => h.1,fun h => Cell.apart.flip h,fun h => h.elim,fun h => h.elim⟩
  refine Passage.edge_limit _ hd ?_ w.far w.support (fun n => (w' n).support) _
  intro U i j ht
  have h₁ := (Passage.atom m.net m.circles hr m.scale h hB w ht).limit
  let J := algebra W (envelope u) D
  have h₂ : J (U ∪ {i} ∪ {j}) ≤ B := by
    refine (w.tested.base.mono ht.valid).trans ?_
    rwa [w.belt.algebra_eq w.chart]
  have hv (S : Finset (Finset ι)) (hs : S ⊆ U ∪ {i} ∪ {j}) :=
    h.relative hΩ ((w.tested.base.mono hs).trans h₂)
  have he := (w.tested.reads ht).1
  rw [Parity.Represents] at he
  rw [he]
  have hu := (h₁.sub_const (observed J G.vacuum U {i} {j}).toReal).add
    ((((hv (U ∪ {i}) Finset.subset_union_left).add
      (hv (U ∪ {j}) (Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl))).sub
      (hv U (Finset.subset_union_left.trans Finset.subset_union_left))).sub
      (hv (U ∪ {i} ∪ {j}) Finset.Subset.rfl))
  exact hu.congr fun n => ((w' n).tested.reads ht).1.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Local
end
