module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Mean

/-! Mean zero is propagated through the measured column and its
causal reconstruction. This also applies to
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

theorem centered_field (he : Couple.Expansion hh hq hs Λ M L Z b W)
    (hΛ : ∀ i < n, ∀ x, Centered (Λ i x))
    (hZ : ∀ i ≤ n, Centered (Z i))
    (u : ℕ → E) (i : ℕ) (hi : i ≤ n) :
    Centered (Source.field L W u i) := by
  induction i with
  | zero => rw [Source.initial he]; exact hZ _ hi
  | succ i ih =>
    rw [Source.equation he u i hi]
    exact ((Centered.advance (ih (Nat.le_of_succ_le hi)) _ _ _).add
      (hZ _ hi)).add (Centered.advance (hΛ i hi _) _ _ _)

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

theorem Seed.centered (w : Seed Y B G K M₀ U₀ hc hκ hq E hN hs)
    (hν : IsFreeBoundaryState betaChi ν) {s : ι}
    (he : Genuine Y (3*K s+1) (w.record s))
    (hh : ∀ i, Homogeneous (chain q (a s) i))
    (hstep : ∀ i < 2*K s, v.K.push (chain q (a s) i) = chain q (a s) (i+1))
    {p : ℕ} {d : ℝ} {D : ℕ → ℝ} {z : ℕ → Update.Layers A}
    (hp : 2 ≤ p) (hd : 0 < d)
    (hz : ∀ i ≤ 2*K s, Admissible v.U.letter (chain q (a s) i) p d (D i) (z i))
    (b : ℕ → Reverse.Row A (S s)) (x : X) (j : ℕ) (hj : j ≤ 2*K s) :
    Centered (w.field s z b x j) := by
  have ht : 2*K s ≤ 3*K s+1 := by omega
  have h := he.expansion ht hh (fun i => positive (hq s i) hκ) hstep z
  unfold Seed.field Reverse.potential
  exact centered_field h
    (fun i hi y => Spin.Signal.centered_word (he.recorded.reads i (hi.trans_le ht) y)
      (Spin.Signal.spread_even hν (Y.even _ _) (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _) _))
    (fun i hi => Centered.layers (positive (hq s i) hκ) hp hd (hz i hi).decays (hz i hi).mean) _ j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
