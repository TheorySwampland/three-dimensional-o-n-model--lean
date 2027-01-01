module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical

/-! Use the exact posterior derivative for the linear field
part of the reverse forcing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Jet (Series Fields Laws Solvers forcing input following)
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


open Update.Dual (reading reading_apply)

def cause (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (Y : Fields X q) (F : Laws A X S) (n s : ℕ) (x : X) (i : ℕ) : Reverse.Row A (S s) :=
  (forcing hκ hq hc Y F n s x i).2 +
    reading hc (positive (hq s i) hκ) 1 (Jet.layers hκ (hq s) (Y s x) n i)
      (Update.average (positive (hq s (i+1)) hκ) (S s))

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem recurrence (s : ℕ) (x : X) (i : ℕ) (ht : K.push (q s i) = q s (i+1))
    (he : Interior.defect hc hκ (hq s) (F s x n) (Jet.layers hκ (hq s) (Y s x) n) i =
        (forcing hκ hq hc Y F n s x i).2) (f : Reverse.Test A (S s)) :
    F s x n i f = cause hc hκ hq Y F n s x i f +
      F s x n (i+1) (Reverse.predict hc hκ (hq s) (S s) i f) := by
  have hu := LinearMap.congr_fun he f
  rw [Interior.defect,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply] at hu
  rw [cause,LinearMap.add_apply,reading_apply,Update.response_first hc _ _ ht]
  exact sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hu)

theorem dynamics (h : Series l R β hc hκ hq hh D hN hs u w r Y F) (n : ℕ)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, K.push (q s i) = q s (i+1)) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      (∀ i < 2*R s, cause hc hκ hq Y F n s x i 1 = 0) ∧
      ∀ j ≤ 2*R s, F s x n j = Reverse.backward (Reverse.predict hc hκ (hq s) (S s))
        (cause hc hκ hq Y F n s x) (2*R s) j := by
  filter_upwards [ht,terminal h n,normalized h n] with s ht he hn x hx
  obtain ⟨hz,he⟩ := he x
  have hu (i : ℕ) (hi : i < 2*R s) := recurrence s x i (ht i hi) (he i hi)
  constructor
  · intro i hi
    have hv := hu i hi 1
    rw [Reverse.predict_one,hn x hx i hi.le,hn x hx (i+1) hi,add_zero] at hv
    exact hv.symm
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => rw [hz,Reverse.backward_terminal]
  | of_succ i hi ih =>
    apply LinearMap.ext
    intro f
    rw [hu i hi,Reverse.backward_step _ _ hi,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
