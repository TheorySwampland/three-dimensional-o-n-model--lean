module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Answer

/-! Canonical layers of the calibrated finite solve can be used
directly in the next nonlinear source. The symmetry also covers
the endpoint correction of the solve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference NonGaussian Critical
open Meet.Reading (Hilbert positive)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement chain)
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {n : ℕ}
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {hh : ∀ i, Homogeneous (q i)} {hq : ∀ i S x, 0 < entries (q i) S x}
    {hs : ∀ i < n, K.push (q i) = q (i+1)} {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}
    {M : ℕ → ℕ → E →ₗ[ℝ] E} {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)}
    {Z : ∀ i, Hilbert (q i)} {b : ℕ → ℕ → E} {W : ∀ _ j : ℕ, Hilbert (q j)}
    {β : Group3 →* Equiv.Perm A}

theorem fixed_field (he : Couple.Expansion hh hq hs Λ M L Z b W)
    (h : ∀ i, Symmetric β (q i)) (hK : Respects β K)
    (hΛ : ∀ i < n, ∀ x, Fixed (h i) hK (Λ i x))
    (hZ : ∀ i ≤ n, Fixed (h i) hK (Z i))
    (u : ℕ → E) (i : ℕ) (hi : i ≤ n) :
    Fixed (h i) hK (Source.field L W u i) := by
  induction i with
  | zero => rw [Source.initial he]; exact hZ _ hi
  | succ i ih =>
    rw [Source.equation he u i hi]
    exact ((Fixed.advance (ih (Nat.le_of_succ_le hi)) _ _ _ _).add
      (hZ _ hi)).add (Fixed.advance (hΛ i hi _) _ _ _ _)

end

universe u

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m N : ℕ} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {v : Model Q Δ m A} {q : ℕ → Letters A} {Y : Measurement I ν v.K v.U.letter q}
    {ι : Type} {G : Filter ι} {a K S : ι → ℕ} {B κ : ℝ}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hc : Meet.Mixing.Interior v.K} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

theorem Seed.invariant (w : Seed Y B G K M₀ U₀ hc hκ hq E hN hs)
    (hν : IsFreeBoundaryState betaChi ν) {s : ι}
    (he : Genuine Y (3*K s+1) (w.record s))
    (hh : ∀ i, Homogeneous (chain q (a s) i))
    (hstep : ∀ i < 2*K s, v.K.push (chain q (a s) i) = chain q (a s) (i+1))
    {p : ℕ} {d : ℝ} {D : ℕ → ℝ} {z : ℕ → Update.Layers A}
    (hp : 2 ≤ p) (hd : 0 < d)
    (hz : ∀ i ≤ 2*K s, Admissible v.U.letter (chain q (a s) i) p d (D i) (z i))
    (b : ℕ → Reverse.Row A (S s)) (x : X) (j : ℕ) (hj : j ≤ 2*K s) :
    Update.Invariant v.U.letter (canon (positive (hq s j) hκ) (w.field s z b x j)) := by
  have ht : 2*K s ≤ 3*K s+1 := by omega
  have h := he.expansion ht hh (fun i => positive (hq s i) hκ) hstep z
  have hv : Fixed (he.symmetric hν j) (respects v) (w.field s z b x j) := by
    unfold Seed.field Reverse.potential
    exact fixed_field h (he.symmetric hν) (respects v)
      (fun i hi => he.column hν i (hi.trans_le ht))
      (fun i hi => Fixed.layers _ _ hp hd (hz i hi).decays (hz i hi).carry) _ j hj
  exact hv.canonical _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
