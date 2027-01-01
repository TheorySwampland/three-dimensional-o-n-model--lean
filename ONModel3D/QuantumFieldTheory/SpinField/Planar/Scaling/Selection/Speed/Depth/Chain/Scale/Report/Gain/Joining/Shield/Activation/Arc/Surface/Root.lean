module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Pairing

/-! Evaluate every contact, drift, shell, bulk and seam term through one measured decoder into the whole spherical diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Transfer (Values RootPair)
open Precision.Seed (Bare)

variable {κ' : Type} {G : Frame κ'} {u r c : ℝ} {X : Finset Site} {β γ : Wide}

variable (φ : Tile G u r X → State I Z M n)
    (b ℓ : Tile G u r X → ℝ)
    (hφ : Measurable φ) (hb : Measurable b) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ y, |b y| ≤ C)

variable {w : State I Z M n} {v : Fiber G u r X} {ρ σ ξ B : ℝ} {L : ℝ → ℝ}
    {D : Bare G u r X γ η B}

open Acceleration.Start
open Acceleration.Start.Transfer.RealArc (Rates)
open Network.Flow.Room

variable {F₀ : Frame κ'} {o : F₀.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F₀.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F₀ G c γ o g x y}
    {ι : Type} [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ']
    [Nonempty κ'] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {T : Tuning κ'} {S : F₀.Solvable ι T d o W}
    {j₀ : ℝ → Fin d → ℝ}
    {K M₀ b₀ : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C₀ : Rates}
    {E : Set (Flow.Family × Network.Volume.Space)}
    (A : Seam.Full e S hK hc j₀ u r C₀ M₀ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hu : Acceleration.Start.Transfer.Bulk.Size G u r b₀) (hw : γ.val < η.val)
    (hE : MeasurableSet E)

theorem Reads.root (hR : Reads a R t k V)
    (hβ : γ.val ≤ β.val)
    (hi : charge a w * ρ = σ * Slot.price G β.val v.val)
    (hk : σ * Acceleration.Start.Transfer.amount c v.val = k w.2.val * ξ)
    (hp : ∀ y : Tile G u r X, Slot.price G β.val y.2.val * b y * k (φ y).2.val =
      Acceleration.Start.Transfer.amount c y.2.val * ℓ y * charge a (φ y)) :
    Answers (position φ b hφ hb hC h₁ ρ (A.bare h hs hu hw hE X) β v)
      R (charge a w) (k w.2.val) t (fun s =>
        ξ * Seam.Full.response e S j₀ b₀ E s β v (exterior φ ℓ V s)) := by
  refine position_answers φ b hφ hb hC h₁ hi hk ?_
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto 0
  filter_upwards [A.forward h hs hu hw hE,
    ht.eventually (hR.output φ b ℓ hφ hb hC h₁ hp)] with z hz he
  exact hz hβ v (Surface.output φ b hφ hb hC h₁ R (t+z)) (exterior φ ℓ V (t+z)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
