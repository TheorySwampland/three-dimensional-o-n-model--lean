module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Index
public import UniqueCFT.Entropy.Contact.Interior
import UniqueCFT.Entropy.Loop.Column.Mutual

/-! A single countable collection of probes recovers the inner and
outer comparisons for all bounded windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Time.Lower.Contact (index)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {A B X Y : Set ℂ} {y N : ℝ} {S : Finset Sweep.Site → ℝ}

theorem probe_inside (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (ha : IsOpen A) (ha' : Bornology.IsBounded A)
    (hb : IsOpen B) (hb' : Bornology.IsBounded B)
    (hd : Disjoint (closure A) (closure B)) (hf : FiniteInfo Ω (M A) (M B))
    (hy : y < mutualInfo Ω (M A) (M B)) :
    ∃ p q : ProbeIndex, closure (probeBase p) ⊆ A ∧ closure (probeBase q) ⊆ B ∧
      y < mutualInfo Ω (M (probeBase p)) (M (probeBase q)) := by
  obtain ⟨p,hp⟩ := exists_probe_exhaustion ha
  obtain ⟨q,hq⟩ := exists_probe_exhaustion hb
  have h := hf.tendsto_inner_left hΩ (hm.locality (hd.mono subset_closure subset_closure))
    (hp.inner hm.isotone hc ha ha' Ω)
  obtain ⟨i,hi⟩ := (h.eventually_const_lt hy).exists
  have h' := (hf.mono hΩ (hm.isotone (hp.subset i)) le_rfl).tendsto_inner hΩ
    (hq.inner hm.isotone hc hb hb' Ω)
  obtain ⟨j,hj⟩ := (h'.eventually_const_lt hi).exists
  exact ⟨p i,q j,hp.inside i,hq.inside j,hj⟩

theorem probe_outside (hx : IsOpen X) (hx' : Bornology.IsBounded X) (hi : closure A ⊆ X) :
    ∃ p : ProbeIndex, A ⊆ probeBase p ∧ closure (probeBase p) ⊆ X ∧
      Sweep.Window (probeBase p) := by
  obtain ⟨p,hp,hp'⟩ := index hx (hx'.subset (subset_closure.trans hi)).isCompact_closure hi
  exact ⟨p,subset_closure.trans hp,hp',(isOpen_probeBase p).measurableSet,
    hx'.subset (subset_closure.trans hp')⟩

theorem scaled_mono (hs : Submodular S) (hN : 0 < N)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hx : Sweep.Window X) (hy : Sweep.Window Y)
    (hi : A ⊆ X) (hj : B ⊆ Y) (hd : Disjoint X Y) :
    mutualCost S (magnify N A) (magnify N B) ≤ mutualCost S (magnify N X) (magnify N Y) := by
  exact Column.mutual_mono hs (ha.magnify hN) (hb.magnify hN) (hx.magnify hN)
    (hy.magnify hN) (image_mono hi) (image_mono hj)
    ((disjoint_image_iff (MulAction.injective₀ hN.ne')).mpr hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
