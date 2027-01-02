module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Match.Piece

/-! For a plain exterior its printed length is the only extra
capacity required. In particular a pair of reference ends costs
two positions at every clock and every arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point radius)
open Reconcile.Endpoint (length)
open Reconcile.Dynamic (dual)
open Exterior.Measured (state_plain)
open Exterior.Measured.Restrict (reproduce cardinality)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ} {t₀ t : F.Tone}
    {L : Space Direction →ₗ[Direction] Direction} {O : Multiset Flow.Mark.Leg → Prop}
    {k P m : ℕ} {A B Z : ℝ} {z ξ : Point 2} {a j : ℤ}
    {f : Flow.Family → Direction} {v : Flow.Family} {N : Tuning κ}

local notation "g" => (ξ,F.tone j)

theorem plain (h : Access t₀ b L O P z a B k Z f)
    (hs : Measure.Scope t₀ t z a v A) (hv : Plain v) (hP : v.1+2*length F ≤ P)
    (he : F.ends = b.ends) (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    (hu : Room.Ample F N F.bound) (hc : Room.ClearAt F v g)
    (hA : 2 ≤ A) (hB : reserve F * A ≤ B)
    (ha : |(a:ℝ)| ≤ A) (hj : |(j:ℝ)| ≤ A) (hm : (m:ℝ) ≤ A)
    (hz : radius (z + F.period^a • ξ - origin t₀) ≤ Real.exp A) :
    Prices F b L k Z f v g m := by
  have ht := hu.terminal hf hp hc
  have hs' : Measure.Supported (Measure.Mixed O v.1) (Flow.Mark.word Direction v) := by
    rw [← reproduce]
    exact Measure.supported (Or.inl ⟨0,_,Or.inr rfl,(cardinality v).le,(zero_add _).symm⟩)
  constructor
  · have hAB := (le_mul_of_one_le_left (zero_le_two.trans hA) (reserve_one F)).trans hB
    obtain ⟨L',ha',hr⟩ := h v (fun _ => ⟨t,widen hs hAB⟩)
    rw [observation,state_plain b L' _ hf hc.legal hv,(ha'.extend hP).read hs'] at hr
    rw [observation,state_plain b L _ hf hc.legal hv]
    exact hr
  · intro i
    obtain ⟨L',ha',hr⟩ := h _ (placed hf hA hB ha hj hm hz i (ht.limb i m))
    obtain ⟨he',hr'⟩ := pieces he (ha'.extend hP) (ξ,F.tone j) m i
    have hb : observation b F L' (inside F g m i) = observation b F L (inside F g m i) := by
      rw [inside,observation,observation,Touch.bare b _ _ hf hp hc.power,Touch.bare b _ _ hf hp hc.power]
      exact (congrArg L' he').trans hr'
    rw [hb] at hr
    exact hr
  intro i
  obtain ⟨L',ha',hr⟩ := h _ (attached hf hA hB ha hj hm hz i hs (ht.joined i m))
  have hb : observation b F L' (Flow.join v (inside F g m i)) =
      observation b F L (Flow.join v (inside F g m i)) := by
    rw [inside,observation,observation,Touch.arm b L' _ hf hc hp i m hu,
      Touch.arm b L _ hf hc hp i m hu,Touch.reader_plain b L' _ hf hc hv,
      Touch.reader_plain b L _ hf hc hv]
    exact pair he (ha'.extend hP) hs' _ m i
  rw [hb] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
