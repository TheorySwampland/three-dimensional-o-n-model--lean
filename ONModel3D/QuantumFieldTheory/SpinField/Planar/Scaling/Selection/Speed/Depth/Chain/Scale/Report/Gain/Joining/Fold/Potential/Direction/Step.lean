module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Sum

/-! Read an arbitrary physical direction before and after a full cell at the same moving center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm)
open Actual.Ancestor.Insert (before after)
open Reverse (Test)

namespace Directions

variable (d : Directions p B)

def columnAt (ξ : X) : Fields X p.q := fun s x n i => d.field s x n i ξ

theorem columnAt_basis (b : I) :
    d.columnAt (B b) = Center.corrected hκ p.lower p.F (d.V b) := by
  funext s x n i
  exact d.field_basis s x n i b

theorem step (hnative : ∀ n, Native g hκ p.lower (fun s => p.R s+1) p.Y p.F n)
    (hj : Tendsto j l g) (ha : PositiveScale l α)
    (hr : window α =o[l] fun s => (p.R (j s):ℝ)) (k b P : ℕ) :
    ∀ᶠ s in l, ∀ n ≤ radius α b s, ∃ hn : combine n m ≤ S (j s),
      ∀ {u v₀ : ℕ} (hu : u ≤ n) (hv : v₀ ≤ n), window α s ^ 2 ≤ u → window α s ^ 2 ≤ v₀ →
      ∀ x, ‖x‖ ≤ 1 → ∀ ξ, ‖ξ‖ ≤ 1 → ∀ f : Test A n, (∀ y, |f y| ≤ 1) →
        testNorm k 1 (before hκ p.lower v.interior p.F (d.columnAt ξ)
          (j s) x (p.R (j s)) hn hu f -
          after hκ p.lower p.F (d.columnAt ξ) (j s) x (p.R (j s))
            ((le_combine n m).trans hn) hv f) ≤ α s^P := by
  have hS := p.supply hj ha hr
  have hb (i : I) := Insert.moving_returns p.series p.state p.physical p.steps p.displayed
    hnative (d.solved i) p.shield hj ha hr hS k b (P+1)
  obtain ⟨M,_,hM⟩ := Advance.Forward.ceiling ha
    (Insert.fine_bound ha (Shift.Scale.bounded_radius ha b) m)
  filter_upwards [(eventually_all_finset (univ : Finset I)).mpr (fun i _ => hb i),
    Lattice.absorb ha (Fintype.card I) P,hM,hS M]
    with s hs₁ hs₂ hs₃ hs₄ n hn
  have hh := ((Update.Ring.combine_mono m hn).trans hs₃).trans hs₄
  refine ⟨hh,fun {u v₀} hu hv hu' hv' x hx ξ hξ f hf => ?_⟩
  let W : I → Fields X (p.q ∘ j) :=
    fun i s => Center.corrected hκ p.lower p.F (d.V i) (j s)
  let V : Fields X (p.q ∘ j) := fun s => d.columnAt ξ (j s)
  have hw (s : ℕ) (x : X) (n i : ℕ) :
      V s x n i = ∑ b, ⟪B b,ξ⟫ • W b s x n i := d.field_apply (j s) x n i ξ
  have h₀ (b : I) : |⟪B b,ξ⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (B b) ξ
    rw [B.orthonormal.norm_eq_one b,one_mul] at h
    exact h.trans hξ
  have ht := Insert.returns_sum (q := p.q ∘ j) (S := S ∘ j)
    (hq := fun s => p.lower (j s)) (hκ := hκ) (hc := v.interior) (F := fun s => p.F (j s))
    (R := p.R ∘ j) (a := α) (k := k) (B := b) (s := s)
    (fun i => ⟪B i,ξ⟫) W hw h₀ hs₂ (fun i => hs₁ i (mem_univ _))
  exact ht n hn hh hu hv hu' hv' x hx f hf

end Directions

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
