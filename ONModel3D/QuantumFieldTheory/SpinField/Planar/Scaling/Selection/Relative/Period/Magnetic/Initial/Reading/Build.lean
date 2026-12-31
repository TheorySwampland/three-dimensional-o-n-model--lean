module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Actual

/-! Assemble the exterior tests for the low and high marked sheets.
On the low sheet the same test serves both roles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Finset Critical MeasureTheory
open Slot (Room Mass Local SpectralWindow point readAt)
open Mark (Book Space)
open Mark.Orbit (push)
open Initial.Window (shrink)
open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Detector detector)
open Stress.Fusion.Odd (Full)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {u q Δ σ γ : ℝ}
    {η : Wide} {o o₀ : F.Tables} {Q : FieldLaw 2} {B k : ℕ}
    {J : Space ℝ →ₗ[ℝ] ℝ} {b : Book κ} {D : Module.End ℝ (κ → ℝ)}
    {R : Report.Replacement F u Δ σ}

def Colors (h : Room F u η γ) (o : F.Tables) : Prop :=
  ∀ (t : Signed (Fin 2)) (i : Fin 2) {y : Point 2}, 1 + F.protect < ‖y‖ →
    ∀ (n : ℕ) (M : Mass F u),
    N.eval _ (shrink h n (push t⁻¹ M))
      (readAt h.fit.one h.upper η (single i y) o (F.slice o η.width)) =
    t.sign i * N.eval _ (shrink h n M)
      (readAt h.fit.one h.upper η (single (t.perm i) y) o (F.slice o η.width))

theorem build (h : Room F u η γ) (p : Slot.Placement F u) (s : System Q Δ)
    (g : Layout F u q) (hB : 1 < B) (hodd : _root_.Odd B) (hb : F.ratio.val = B)
    (hσ : 0 < σ) (hΔ : 0 ≤ Δ) (ha : Admissible F η Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hf : Full (normalizedKernel Q) Δ)
    (hJ : Mark.Agrees J (normalizedKernel Q) Δ)
    (ht : b.Printed J D F (Network.Flow.value F.cost F.period_pos o₀ η.width))
    (hu : Unmarked η o o₀)
    (hi : Place.Invariant F (Network.Flow.value F.cost F.period_pos o η.width))
    (hc : Colors h o) (hr : Place.Substitute h o R)
    (hl : ∀ j, R.leg j R.base = F.ends.unit.val^(-Δ) • point η (h.centerLeg p j)) :
    Nonempty (Sheet η R g s B) := by
  obtain ⟨a⟩ := detector (1+F.protect)
  choose L hL using fun i => probe h.fit.one h.upper η i o (F.slice o η.width) (a.probe_compact Δ)
  choose T hT using fun i => probe h.fit.one h.upper η i o₀ (F.slice o₀ η.width) (a.probe_compact Δ)
  refine ⟨⟨γ,h,o,o₀,hu,hB,hσ,hΔ,ho,hf,a,L,T,?_,hL,hi,?_,hr,?_⟩⟩
  · exact fun i => ⟨⟨J,b,D,_,hJ,ht,Mobius.Table.symmetric s.geometry.conformal,s.moments⟩,
      ha,s.regular,s.normalized,hodd,hb,a.probe_compact _,fun _ => a.probe_far,hT i⟩
  · intro t i n M
    rw [hL,hL,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ⇑(a.probe Δ)
    · dsimp only
      rw [hc t i (a.probe_far hy),mul_left_comm]
    simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul,mul_zero]
  exact fun i => normalized_leg (h := h) s hJ ht hu p hl a (hL i)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {h : Room F u η (F.ratio.val^(Δ+2*σ))} {p : Slot.Placement F u}
    {v : SpectralWindow o η Δ (F.ratio.val^(Δ+2*σ))}
    {s : System Q Δ} {g : Layout F u q}

def Data.sheet (C : Data h p v k g s B)
    (hi : Place.Invariant F (Network.Flow.value F.cost F.period_pos o η.width)) :
    Sheet η (Report.source h p v k) g s B :=
  ⟨_,h,o,o,fun _ _ => rfl,C.larger,C.pos,C.dimension,C.orthogonal,C.full,C.detector,
    C.test,C.test,C.reads,fun i => (C.reads i).probe,hi,C.transfers,C.replaces,C.normalized⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
