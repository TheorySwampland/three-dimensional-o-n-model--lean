module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Changing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Cost

/-! Place a measured local physical root in the common spherical derivative with both variable conversion factors and their joint coefficient budget. -/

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

open Residue (coeffApply)
variable (φ : Tile G u r X → State I Z M n) (hφ : Measurable φ)
    {b : ℝ → Table.Map (Tile G u r X)} {ℓ : ℝ → Tile G u r X → ℝ}
    {ρ σ ξ : ℝ → ℝ} {w : State I Z M n} {v : Fiber G u r X} {B : ℝ}
    {D : Bare G u r X γ η B} {L : ℝ → ℝ}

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

theorem Reads.global (hR : Reads a R t k V)
    (hβ : γ.val ≤ β.val) (hη : β.val ≤ η.val)
    (hb : AnalyticAt ℝ (fun s => ρ s • b s) t)
    (hi : ∀ᶠ s in 𝓝 t, charge a w * ρ s = σ s * Slot.price G β.val v.val)
    (hk : ∀ᶠ s in 𝓝 t, σ s * Acceleration.Start.Transfer.amount c v.val = k w.2.val * ξ s)
    (hp : ∀ᶠ s in 𝓝 t, ∀ y : Tile G u r X, Slot.price G β.val y.2.val * b s y * k (φ y).2.val =
      Acceleration.Start.Transfer.amount c y.2.val * ℓ s y * charge a (φ y)) :
    Answers (weighted φ hφ t ρ b (A.bare h hs hu hw hE X) β v)
      R (charge a w) (k w.2.val) t (fun s =>
        ξ s * Seam.Full.response e S j₀ b₀ E s β v (exterior φ (ℓ s) V s)) := by
  refine weighted_answers φ hφ hβ hη hb hi hk ?_
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto 0
  filter_upwards [A.forward h hs hu hw hE,ht.eventually (hR.time φ hφ hp)] with z hz he
  exact hz hβ v (by_test φ hφ (b (t+z)) (R (t+z))) (exterior φ (ℓ (t+z)) V (t+z)) he

omit [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ'] in
theorem weighted_bound {D₀ H : ℝ} (hβ : γ.val ≤ β.val) (hη : β.val ≤ η.val)
    (hb : AnalyticAt ℝ (fun s => ρ s • b s) t) (hd : 0 ≤ D₀) (hH : B ≤ H)
    (hℓ : ∀ i, ‖coeff t (fun s => ρ s • b s) i‖ ≤ D₀ * H^i)
    (j : ℕ) :
    ‖weighted φ hφ t ρ b D β v j‖ ≤
      D₀*(X.card + Slot.size G v.val) * (2*H)^(j+1) := by
  have hB := zero_le_one.trans D.one
  have hA : 0 ≤ (X.card:ℝ) + Slot.size G v.val :=
    add_nonneg (Nat.cast_nonneg _) (Acceleration.Start.cost_nonneg G v.val)
  exact price_bound φ hφ hb hd (hB.trans hH) hA hℓ
    (fun i => (D.cost β hβ hη i v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hH _) hA)) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
