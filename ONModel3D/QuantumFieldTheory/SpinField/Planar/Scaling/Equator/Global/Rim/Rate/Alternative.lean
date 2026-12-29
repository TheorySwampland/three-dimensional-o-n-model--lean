module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Monotone

/-! Initialization using the exterior limit and the two endpoints of a
slit. For a family of states, the convergence of the buffers and the
initial slit estimates are only used separately in each state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K κ ν : ℝ}

/-- Initialize the recurrence using the measured slit and the
vanishing exterior price for a fixed test. -/
theorem alternative (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hext : ExteriorDecay S) (hf : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K)
    (hi : ∀ {q : ℝ}, 0 < q → q ≤ 1/8000 → ∃ D : ℝ, 0 ≤ D ∧ Opened S q D)
    (hk : 1/8 ≤ κ) (hκ : κ < 1) (hr : Rule (G S) κ) (hν : ν < 1) :
    Power (G S) κ ν :=
  bound_tail hk hκ (ordered hs he) hr
    ⟨1/8000,by norm_num,fun _ hq hu => seam hs hext hq hu (hi hq hu)⟩
    (exterior hs he hext hf hK hh) hν

/-- Obtain a single relative height and coefficient for a whole family.
Only the expansion estimate must use common constants. -/
theorem family {ι : Type*} {s : ι → Finset Sweep.Site → ℝ} {m k : ι → ℝ}
    {c C δ : ℝ} (hs : ∀ i, StripEntropy (s i) (m i)) (he : ∀ i, ExteriorMonotone (s i))
    (hext : ∀ i, ExteriorDecay (s i)) (hf : ∀ i, Inner.FlipInvariant (s i))
    (hK : ∀ i, 0 ≤ k i) (hh : ∀ i, Step.HalfBound (s i) (k i))
    (hi : ∀ i, ∀ {q : ℝ}, 0 < q → q ≤ 1/8000 → ∃ D : ℝ, 0 ≤ D ∧ Opened (s i) q D)
    (hk : 1/8 ≤ κ) (hκ : κ < 1) (hc : 0 < c) (hu : c ≤ 1)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hr : ∀ q : ℝ, 0 < q → q ≤ δ → ∃ D : ℝ, 0 ≤ D ∧
      ∀ i, Expansion (G (s i)) κ c C D q)
    (hν : ν < 1) :
    ∃ t B : ℝ, 0 < t ∧ 0 ≤ B ∧ ∀ i, ∀ r h : ℝ, 0 < r → 0 < h → h ≤ t*r →
      G (s i) r (κ*r) h ≤ B*(h/r)^ν := by
  refine uniform_tail (f := fun i => G (s i)) hk hκ hc hu hC
    (lt_min hδ (by norm_num : (0:ℝ) < 1/8000))
    (fun i => ordered (hs i) (he i))
    (fun q hq hl => hr q hq (hl.trans (min_le_left _ _))) ?_
    (fun i => exterior (hs i) (he i) (hext i) (hf i) (hK i) (hh i)) hν
  intro i q hq hl
  have hp := hl.trans (min_le_right _ _)
  exact seam (hs i) (hext i) hq hp (hi i hq hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
