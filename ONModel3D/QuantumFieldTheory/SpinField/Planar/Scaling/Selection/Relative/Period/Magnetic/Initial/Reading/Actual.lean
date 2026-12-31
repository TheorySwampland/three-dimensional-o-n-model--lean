module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Source

/-! Construct the compact detector family from the reference law and
the printed marked table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Finset Critical MeasureTheory
open Slot (Room Mass Local SpectralWindow)
open Mark (Book Space Similar Keeps gram)
open Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Detector detector)
open Stress.Fusion.Odd (Full)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Network.Flow.Frame κ} {u q Δ σ : ℝ} {η : Wide} {o : F.Tables}
    {Q : FieldLaw 2} {B k : ℕ}
    {h : Room F u η (F.ratio.val^(Δ+2*σ))} {p : Slot.Placement F u}
    {J : Space ℝ →ₗ[ℝ] ℝ} {b : Book κ} {D : Module.End ℝ (κ → ℝ)}

theorem actual (v : SpectralWindow o η Δ (F.ratio.val^(Δ+2*σ))) (s : System Q Δ)
    (g : Layout F u q) (hB : 1 < B) (hodd : _root_.Odd B) (hb : F.ratio.val = B)
    (hσ : 0 < σ) (hΔ : 0 ≤ Δ) (ha : Admissible F η Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hf : Full (normalizedKernel Q) Δ)
    (hJ : Mark.Agrees J (normalizedKernel Q) Δ)
    (ht : b.Printed J D F (Network.Flow.value F.cost F.period_pos o η.width))
    (he : F.ends = b.ends) (hd : ∀ y, gram F J (D y) = y)
    (hs : Similar J) (hi : Mark.Orbit.Invariant b ℝ) (hg : ∀ a, Keeps J a)
    (hr : Normal.Replaces h p o k) :
    Nonempty (Data h p v k g s B) := by
  obtain ⟨a⟩ := detector (1+F.protect)
  choose L hL using fun i => probe h.fit.one h.upper η i o (F.slice o η.width) (a.probe_compact Δ)
  refine ⟨⟨hB,hσ,hΔ,ho,hf,a,L,?_,?_,hr,?_⟩⟩
  · exact fun i => ⟨⟨J,b,D,_,hJ,ht,Mobius.Table.symmetric s.geometry.conformal,s.moments⟩,
      ha,s.regular,s.normalized,hodd,hb,a.probe_compact _,fun _ => a.probe_far,hL i⟩
  · intro t i n M
    rw [hL,hL,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ⇑(a.probe Δ)
    · dsimp only
      rw [color h t ht he hd hs hi hg i (a.probe_far hy),mul_left_comm]
    simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul,mul_zero]
  exact fun i => normalized h p v k s hJ ht a i (hL i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
