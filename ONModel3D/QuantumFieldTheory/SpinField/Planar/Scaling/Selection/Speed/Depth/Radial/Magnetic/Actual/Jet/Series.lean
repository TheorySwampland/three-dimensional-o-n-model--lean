module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Advance

/-! Simultaneously solve all degrees on each physical interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference NonGaussian
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

structure Series (l : Filter ℕ) (R : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hh : ∀ s i, Homogeneous (q s i)) (D : Detector A X) (hN : D.sites ⊆ box N)
    (hs : ∀ s, N ≤ S s) (u : ∀ n, Sampling X (n+1))
    (w : Solvers q S X) (r : ℝ) (Y : Fields X q) (F : Laws A X S) : Prop where
  rate : r ∈ Set.Ico (0:ℝ) 1
  built : ∀ s, Built hc hκ (hq s) u (w s) (Y s) (F s)
  stage : ∀ n, Stage l R β hc hκ hq hh D hN hs w r n (forcing hκ hq hc Y F n)

theorem Engine.series (h : Engine l R β hc hκ hq hh D hN hs w r)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)
    (u : ∀ n, Sampling X (n+1)) :
    ∃ Y F, Series l R β hc hκ hq hh D hN hs u w r Y F := by
  choose Y F hb using fun s => build hc hκ (hq s) u (w s)
  refine ⟨Y,F,h.rate,hb,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine h.stage (forcing_tame hκ hq hr ht (fun i hi => (ih i hi).tame hb)) ?_ n
    have hw := (eventually_all_finset (range n)).mpr fun i hi =>
      (ih i (mem_range.mp hi)).equations hb
    filter_upwards [hw,h.symmetric] with s hw hs' x _ i hi
    exact source_valid hc hκ (hq s) h.respects (Y s x) (F s x) i (hs' i)
      fun j hj => ((hw j (mem_range.mpr hj) x).1 i hi.le).1

namespace Series

variable (h : Series l R β hc hκ hq hh D hN hs u w r Y F)

include h in
theorem axis {g : Filter ℕ} (hg : g ≤ l) (x : X) :
    Axis g R β hc hκ hq hh D hN hs x (fun s => Y s x) (fun s => F s x) := by
  refine ⟨fun n k hk => ?_,fun n => ?_,fun n => ?_,fun n => ?_,
    fun n k hk => ?_,fun n => ?_,fun n => ?_⟩
  · obtain ⟨d,hd,hf⟩ := (h.stage n).forward h.built k hk
    refine ⟨d,hd,fun γ hγ => ?_⟩
    obtain ⟨C,hC,hf⟩ := hf γ hγ _ (factor_pos (u n) x)
    exact ⟨C,hC,(hf.filter_mono hg).mono fun s hs => hs x le_rfl⟩
  · obtain ⟨j,t,hj,hb⟩ := (h.stage n).backward h.built
    refine ⟨j,t,hj,fun γ hγ => ?_⟩
    obtain ⟨C,hC,hb⟩ := hb γ hγ _ (factor_pos (u n) x)
    exact ⟨C,hC,(hb.filter_mono hg).mono fun s hs => hs x le_rfl⟩
  · exact (((h.stage n).equations h.built).filter_mono hg).mono
      fun s hs i hi => ((hs x).1 i hi).1
  · exact (((h.stage n).equations h.built).filter_mono hg).mono
      fun s hs i hi => ((hs x).1 i hi).2
  · obtain ⟨d,hd,c,hc',he⟩ := (h.stage n).error h.built h.rate k hk
    obtain ⟨C,hC,he⟩ := he _ (factor_pos (u n) x)
    exact ⟨d,hd,c,hc',C,hC,(he.filter_mono hg).mono fun s hs => hs x le_rfl⟩
  · exact (((h.stage n).equations h.built).filter_mono hg).mono fun s hs => (hs x).2.1
  exact (((h.stage n).equations h.built).filter_mono hg).mono fun s hs => (hs x).2.2

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
