module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Forward

/-! Common scale and precision assumptions for the finite calculation. The two sensor families use separate separation rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory UniqueCFT.Report Reference NonGaussian
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Tier (Route)
open Meet.Taylor (table loss logChange)
open Meet.Reading (Hilbert positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s N k m a I t j n l : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {p q p' q' : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {κ y d D c C L e : ℝ}
open Recovery.Letter.Restart.Symmetry (Group3)
open Spin.Drive (Adjacent)
open Feedback (summed)
open Tier (Slim)
variable {β : Group3 →* Equiv.Perm A} {f f' g g' H : ∀ r, Word A r → ℝ}
    {T b₀ : ℝ} {Z : Hilbert q'}
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Recovery.Letter (Sensor)
variable {δ : ℝ} {L₀ : ℕ} {R : Sensor (Word A m) 0 L₀} {u : ℕ}

structure Scene (P : Precision) (κ y d D e b : ℝ) (u a t m k j I s n l N len card : ℕ) :
    Prop where
  word : JetWindow P κ y a t m N
  enough : Sufficient P j I s d D
  budget : JetBudget P (t+1)
  order : Fibre.order (t+1) k ≤ j
  cover : 2*k ≤ j
  plan : Layout P k (t+1) s n (8*(2*l)) (3*(2*l)) N
  start : s ≤ l
  low : 64*l ≤ N
  high : N ≤ 128*(2*l)
  annuli : 7*Ring.radius s (t+1) ≤ 3*(2*l)
  length : (len:ℝ) ≤ P.H
  alphabet : (card:ℝ) ≤ P.H
  screen : exp (-(d/j*s)) ≤ P.E
  small : y ≤ P.H
  energy : exp (-(e*s)) ≤ P.E
  shift : y^(-(u:ℝ))*exp (-(b*s)) ≤ P.E

variable {len card : ℕ}

theorem Scene.room (h : Scene P κ y d D e b₀ u a t m k j I s n l N len card) :
    Room m s (8*(2*l)) (3*(2*l)) N := by
  have hh := large_room m h.plan.large h.start h.low
  rw [show 8*(2*l) = 16*l by omega]
  exact ⟨hh.cover,by have := h.start; omega,hh.inner,hh.cutoff,hh.size⟩

theorem Scene.boundary (h : Scene P κ y d D e b₀ u a t m k j I s n l N len card)
    (hκ : 0 < κ) (he : 0 < e) (hb : 0 < b₀)
    (hp : Adjacent β K hκ μ r I d D p p' f f') (hq : Adjacent β K hκ μ r I d D q q' g g')
    (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (hH : Decays q (2*I) e y H)
    (hZ : Couple.Shifts hq.base.homogeneous (2*I) b₀ (y^(-(u:ℝ)))
      (summed q (Relative.variation p q (Tier.average β f) (Tier.average β g))-summed q H)) :
    Boundary P (blockTable q (positive hq.base.lower hκ) m N) j (3*(2*l))
      (logChange (blockTable p (positive hp.base.lower hκ) m N)
        (blockTable q (positive hq.base.lower hκ) m N)) (energyBlock P s H) := by
  have hl := h.enough.le
  have hi := h.enough.extra
  obtain ⟨B,hB,hb',hE⟩ := h.word.boundary hκ hp.base.lower hq.base.lower
    hp.base.homogeneous hq.base.homogeneous hdis hp.averaged hq.averaged h.enough
    h.plan.large h.start h.low h.small he h.energy (hH.mono (by omega) le_rfl le_rfl)
    hb h.shift (hZ.mono (by omega) le_rfl le_rfl)
  exact ⟨B,hB.lower (by omega),hb',hE⟩

theorem Scene.relay (h : Scene P κ y d D e b₀ u a t m k j I s n l N r.length card)
    (hκ : 0 < κ) (hD : 0 ≤ D)
    (hp : Adjacent β K hκ μ r I d D p p' f f') (hq : Adjacent β K hκ μ r I d D q q' g g')
    (tr : Track A r J b G)
    (hcap : ∀ i ≤ N, ∀ x W S, |G (box i) (blockTable p (positive hp.base.lower hκ) m i) x W S| ≤ P.H)
    (hdis : distance (2*((t+2)*j)) a p q ≤ y) :
    Relay P μ r J b G (blockTable p (positive hp.base.lower hκ) m)
      (blockTable q (positive hq.base.lower hκ) m) j s N := by
  have hj : 0 < j := by have := h.enough.order; omega
  refine Relay.of_parcel tr
    (fun {_ _ _} hw => block_crop _ hp.base.homogeneous hw m)
    (fun {_ _ _} hw => block_crop _ hq.base.homogeneous hw m)
    hj h.plan.large h.plan.size h.length hcap h.enough.rate hD h.enough.size h.screen hp.screen ?_
  exact fun _ hi => ((h.word.lower hi).block hκ hp.base.lower hq.base.lower hj hdis).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
