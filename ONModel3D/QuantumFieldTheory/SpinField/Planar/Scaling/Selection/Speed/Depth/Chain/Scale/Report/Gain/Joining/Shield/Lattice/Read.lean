module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Core

/-! Read the intermediate grade from the genuine unpriced sensor
array. The same estimate works with the full rim and with the
narrower rim used in the reference comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}

open Layer.Sensor (pins)

open Layer.Spot (roots Graded Portion Slice)
variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {g : Scene L ℓ N v R o σ}
    {r₀ t₀ : ℕ} {j₀ : Fin s.length}
    {stage : Option (Fin s.length)}

namespace Scene

open Carrier MeasureTheory NonGaussian
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt Placed ValidRun)
open Frontier.Letter.Physical (Inner rimCost)
open Passage.Cover (Canonical)
open Joining.Seed
open History (Disclosure)
open Layer.Spot (Cheap)
open Real (exp)

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Recovery.Letter.Word B m)} {J : Recovery.Letter.Word B m → Law U}
    {G : Balance.Book (Recovery.Letter.Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {τ : Balance.Track B ρ J b₀ G} {Z : Finset Site}
    {rows : Rows L B} {price : PricesAt B m Z} {k : ℕ}
    {κ δ δ₀ A c θ : ℝ} {p₀ : Reference.Letters B}
    {Q : Recovery.Letter.Sensor B 0 ℓ}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]

theorem read (g : Scene L ℓ N v R o σ) (d : ℕ) (mask : Issue L s.length → Prop)
    (τ : Balance.Track B ρ J b₀ G) (price : PricesAt B m Z) (k : ℕ)
    (hν : IsFreeBoundaryState betaChi ν)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (hp : Grade.Price ν δ₀ A c) (hA : 0 < A) (hd : δ ≤ δ₀)
    (hr : ValidRun ν ρ κ δ n p₀ Q) (hn : t.val.1 ≤ n)
    (hu : u.val = .inr (t,stage))
    (ha : ∀ z ∈ box (depthBox m N (cube o v R) (t.val.1+1)), (t.val.1,z) ∈ L.nodes)
    (hg : ∀ z ∈ box (depthBox m N (cube o v R) (t.val.1+1)), Placed rows ρ.kernel Q t.val.1 z)
    (ht : 16 ≤ t₀) (h₁ : t₀ ≤ r₀) (h₂ : r₀ ≤ R) (hh : 0 < θ) :
    Cheap (Inner.probe (g.dossier d mask u) σ b₀ (rows.restart τ price k hν).base
      (patch L ℓ (source u.val) r₀)) θ A c t₀ := by
  have hm := g.covers_slot hu
  let i₀ : ↥(box (depthBox m N (cube o v R) (t.val.1+1))) :=
    ⟨t.val.2,hm (mem_move_box.mpr (by rw [dist_self]; exact Nat.cast_nonneg _))⟩
  have hv : u.val = .inr (roots ha i₀,stage) := hu
  have h₃ := g.parcel mask d ha i₀ hv (h₁.trans h₂) hm
  let H := StatisticalMechanics.move t.val.2 (box r₀)
  have hw := g.outside u.property h₂
  rw [hu] at hw
  refine h₃.cheap hc σ τ price k hν hs hp hA hd hr hn g.separate hg (H := H) ?_ ht ?_ ?_ hh
  · rw [hu]
    exact hw
  · exact fun _ hx => mem_move_box.mpr ((mem_move_box.mp hx).trans (Nat.cast_le.mpr h₁))
  exact fun _ hx => hm (mem_move_box.mpr ((mem_move_box.mp hx).trans (Nat.cast_le.mpr h₂)))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
