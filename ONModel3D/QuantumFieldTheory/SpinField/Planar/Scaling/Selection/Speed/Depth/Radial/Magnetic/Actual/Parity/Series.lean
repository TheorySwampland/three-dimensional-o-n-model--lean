module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Row

/-! Starting from the zero terminal row, propagate symmetry backward at a fixed degree after treating all lower degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity

open Jet (Series Fields Laws Solvers)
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



open Reverse (Row)
open Jet (layers)

variable (b : Series l R β hc hκ hq hh D hN hs u w r Y F)
    (hK : Respects β K) (hz : ∀ᶠ s in l, ∀ i ≤ 2*R s, Symmetric β (q s i))

include b hK hz in
set_option maxHeartbeats 1650000 in
theorem rows (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ∀ i ≤ 2*R s, Fixed β (F s x n i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨j,t,_,g⟩ := b.stage n
    obtain ⟨d,_,e,_,g⟩ := g 2 le_rfl
    obtain ⟨γ,_,B,_,C₁,_,C₂,_,C₃,_,g⟩ := g 1 one_pos
    have h₁ : ∀ᶠ s in l, ∀ d ∈ range n, ∀ x, ∀ i ≤ 2*R s, Fixed β (F s x d i) :=
      (eventually_all_finset (range n)).mpr (fun i hi => ih i (mem_range.mp hi))
    have h₂ := (eventually_all_finset (range (n+1))).mpr
      (fun i _ => (b.stage i).equations b.built)
    filter_upwards [g,hz,h₁,h₂,Integrability.terminal b n] with s hg hq' hF hY hE x j hj
    obtain ⟨ht,_⟩ := hg
    obtain ⟨he,he'⟩ := hE x
    induction hj using Nat.decreasingInduction with
    | self => rw [he]; exact Fixed.zero
    | of_succ i hi hnext =>
      have h₀ := hq' i hi.le
      have h₁ := hq' (i+1) hi
      have hfield (t : ℕ) (ht : t ≤ n) : Update.Invariant β (layers hκ (hq s) (Y s x) t i) :=
        ((hY t (mem_range_succ_iff.mpr ht) x).1 i hi.le).1
      have hf := Parity.forcing hc hκ (hq s) (Y s x) (F s x) i hK h₀ h₁
        (n := n) (fun a ha => hfield a ha.le)
        (fun a ha => hF a (mem_range.mpr ha) x (i+1) hi)
      have hw : Fixed β (Integrability.cause hc hκ hq Y F n s x i) :=
        hf.add ((average h₁ _ _).reading hc _ hK h₀ (hfield _ le_rfl) 1)
      have hr := hnext.predict hc hκ (hq s) i hK h₀ (hfield _ le_rfl)
      have hh : F s x n i = Integrability.cause hc hκ hq Y F n s x i +
          (F s x n (i+1)).comp (Reverse.predict hc hκ (hq s) (S s) i) :=
        LinearMap.ext (Integrability.recurrence s x i (ht i hi) (he' i hi))
      rw [hh]
      exact hw.add hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity
end
