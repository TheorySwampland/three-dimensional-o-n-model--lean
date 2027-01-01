module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Uniform

/-! Use the exact physical level as the state of the sampled comparison, without identifying different time origins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

def state (j : ℕ → ℕ) (s : Time) := p.q (j s.1) (slot p.R j s)

theorem lower (j : ℕ → ℕ) (s : Time) : Lower (state p j s) κ := p.lower _ _

theorem homogeneous (j : ℕ → ℕ) (s : Time) : Homogeneous (state p j s) := p.homogeneous _ _

theorem placed (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    {x : ℕ → X} (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) :
    Position l g y p.R j (state p j) p.q x :=
  ⟨hy,hj,hr,hx,fun _ _ => .of_forall fun _ => rfl⟩

theorem setting (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ)) :
    Setting p.ν p.δ v.interior v.U.letter l y (state p j) (S ∘ j) := by
  have hd := p.compare (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)
  refine ⟨hy,hd.respects,?_,Overlap.Neighbor.wide p.geometry hj hy hr⟩
  intro η hη B _
  obtain ⟨d,_,D',_,ha⟩ := hd.backing.stage 1 le_rfl
  have he := Jet.steps p.geometry p.hh hd.backing.coarse hη
  have hw := Residual.time_limit l y B
  filter_upwards [Residual.inside hy hr B,hw.eventually (hj.eventually he),
    hw.eventually (hj.eventually (p.geometry.spans _ ha))] with i hi hs ht
  rw [state,state,hi.step]
  have ha' := ht (slot p.R j i + 1) (by have := hi.upper; omega)
  exact ⟨hs _ hi.upper,ha'.base.symmetric,by simpa only [chain,after,Nat.add_assoc] using ha'.top.symmetric⟩

theorem route {L : ℕ}
    (h : Geometry.Chosen p.ν v.interior p.ε κ L g w Z p.W.N p.R S p.a)
    (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ)) :
    Inset.RouteTo p.ν v.interior κ p.ε L g Z l y (state p j) (S ∘ j) := by
  refine ⟨p.hz,p.hh,fun T => ?_⟩
  have ht := Geometry.inner_depth (R := p.R ∘ j) hy hr T
  have hu : ∀ᶠ s in l, depth y T s ≤ p.R (j s) :=
    ht.mono fun _ h => by simp only [Function.comp_apply] at h; omega
  refine ⟨Geometry.inset p.a p.R j (depth y T),h.inset_spans hj hu,h.inset_windows hj hu,?_⟩
  filter_upwards [hu,hj.eventually h.large] with s hs h₀
  constructor
  · exact (Real.exp_le_exp.mpr (by exact_mod_cast (show depth y T s ≤ 2*p.R (j s) by omega))).trans
      h₀.2.2
  intro i _
  change Z (p.a (j s)+((((p.R (j s):ℤ)+((i:ℤ)-depth y T s)).toNat)+1)) =
    Z (p.a (j s)+(p.R (j s)-depth y T s)+(i+1))
  apply congrArg Z
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
