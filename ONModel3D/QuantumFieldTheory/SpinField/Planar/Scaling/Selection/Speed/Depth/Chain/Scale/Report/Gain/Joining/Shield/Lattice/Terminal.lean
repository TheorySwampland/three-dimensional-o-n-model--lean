module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Final
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Read

/-! Uniform hit estimate for a raw spin query in the true restarted
volume. The sensor word used in this expectation is sampled from
the same table as the higher grades. -/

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

open Layer.Spot (Bottom)
variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {g : Scene L ℓ N v R o σ}
    {r₀ t₀ : ℕ} {j₀ : Fin s.length}
    {stage : Option (Fin s.length)}

namespace Scene

variable {p₀ : Pixel L}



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
    {κ δ δ₀ A c θ : ℝ} {p₁ : Reference.Letters B}
    {Q : Recovery.Letter.Sensor B 0 ℓ}

open Raw (Weight)
open Layer (Ground terminal)
open Frontier.Letter.Physical (indexDecidable)
open LayerBridge.Exterior (read)
attribute [local instance 2000] indexDecidable

def BasePrice (ν : ProbabilityMeasure (SpinConfiguration 2)) (δ₀ C c : ℝ) : Prop :=
    ∀ {B W Y : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
      [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      {Λ H R S : Finset Site} {w : Weight Λ W} [IsProbabilityMeasure w.law] {f : W → Y}
      {ℓ N t : ℕ} {P : Recovery.Letter.Sensor B 0 ℓ} {p : Reference.Letters B} {κ δ θ : ℝ}
      {i : Site} {T : Finset Site},
      Ground w ν P N H R S T i t f →
      Reported ν p P κ δ → δ ≤ δ₀ → 16 ≤ t → StatisticalMechanics.move i (box t) ⊆ box N →
      i ∈ T → T ⊆ box N → 0 < θ →
      (∫ y, (Layer.terminal w f H R S).hit θ y ∂w.law) ≤ 8/θ * (C*(1+(t:ℝ))^2*exp (-(c*t)))

theorem base_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c ∧ BasePrice ν δ₀ C c :=
  Ground.uniform hν

theorem terminal_hit (g : Scene L ℓ N v R o σ)
    (τ : Balance.Track B ρ J b₀ G) (price : PricesAt B m Z) (k : ℕ)
    (hν : IsFreeBoundaryState betaChi ν)
    (hu : u.val = .inl p₀) (d : ℕ) (mask : Issue L s.length → Prop)
    (ht : 16 ≤ t₀) (ht' : t₀ ≤ R) (f : ↥(box C) → Pixel L)
    (hf : ∀ x, L.slot (.inl (f x)) = x.val) (hi : Function.Injective f)
    (hr : ∀ η i, rows.sensor (f i).1 (f i).2 (LayerBridge.Exterior.read L.region η) = Q.read η i.val)
    (hw : StatisticalMechanics.move (L.slot (.inl p₀)) (box R) ⊆ box C)
    (hp : BasePrice ν δ₀ A c) (hq : Reported ν p₁ Q κ δ) (hd : δ ≤ δ₀) (hh : 0 < θ) :
    (∫ x, ((g.dossier d mask u).probe σ b₀ s (rows.restart τ price k hν).base).hit θ x
      ∂(rows.restart τ price k hν).base.law) ≤ 8/θ*(A*(1+(t₀:ℝ))^2*exp (-(c*t₀))) := by
  let q := g.dossier d mask u
  let W : Weight L.region (L.State B U) := (rows.restart τ price k hν).base
  have : IsProbabilityMeasure W.law := (rows.restart τ price k hν).base_prob
  have hsub : StatisticalMechanics.move (L.slot (.inl p₀)) (box t₀) ⊆ box C :=
    fun _ hx => hw (mem_move_box.mpr ((mem_move_box.mp hx).trans (Nat.cast_le.mpr ht')))
  have hb := g.bottom hu d mask b₀ ht' f hf hw
  have hT : unread q t₀ ⊆ box C := by
    apply Subset.trans sdiff_subset
    change StatisticalMechanics.move (L.slot (source u.val)) (box t₀) ⊆ box C
    rw [hu]
    exact hsub
  change (∫ x, (q.probe σ b₀ s W).hit θ x ∂W.law) ≤ _
  rw [q.terminal_eq σ b₀ W (p := p₀) hu (fun _ hj => g.raw_past hu hj)]
  exact hp (w := W) (hb.ground τ price k hν hi hr) hq hd ht hsub
    (g.untouched hu d mask t₀) hT hh

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
