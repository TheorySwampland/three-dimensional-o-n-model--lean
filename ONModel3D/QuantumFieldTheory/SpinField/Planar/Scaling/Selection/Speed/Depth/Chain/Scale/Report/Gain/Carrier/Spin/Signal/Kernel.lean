module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Expansion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Uniform

/-! At a fixed lag the letter kernel is obtained by propagating
the limiting columns and subtracting the limiting coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Selection.Meet Selection.Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {q : Letters A} {I : Type} [Fintype I]

local notation "E" => I → ℝ

theorem follows_linear {p : ι → Letters A} {V : ∀ i, E →ₗ[ℝ] Hilbert (p i)}
    {W : E →ₗ[ℝ] Hilbert q} (h : ∀ x, Follows l p q (fun i => V i (Pi.single x 1))
      (W (Pi.single x 1))) {u : ι → E} {v : E} (hv : Tendsto u l (𝓝 v)) :
    Follows l p q (fun i => V i (u i)) (W v) := by
  rw [span_basis W v]
  have ht (x : I) := Follows.smul (tendsto_pi_nhds.mp hv x) (h x)
  exact (Follows.sum univ (fun x _ => ht x)).congr
    (.of_forall fun i => (span_basis (V i) (u i)).symm)

def stationaryKernel (P : Hilbert q →L[ℝ] Hilbert q) (U : E →ₗ[ℝ] Hilbert q)
    (M : ℕ → E →L[ℝ] E) : ℕ → E →ₗ[ℝ] Hilbert q
  | 0 => P.toLinearMap.comp U
  | t+1 => P.toLinearMap.comp (stationaryKernel P U M t - U.comp (M t).toLinearMap)

omit [Fintype A] [MeasurableSingletonClass A] [Fintype I] in
theorem kernel_zero (P : Hilbert q →L[ℝ] Hilbert q) (U : E →ₗ[ℝ] Hilbert q)
    (M : ℕ → E →L[ℝ] E) (x : E) : stationaryKernel P U M 0 x = P (U x) := rfl

omit [Fintype A] [MeasurableSingletonClass A] [Fintype I] in
theorem kernel_succ (P : Hilbert q →L[ℝ] Hilbert q) (U : E →ₗ[ℝ] Hilbert q)
    (M : ℕ → E →L[ℝ] E) (t : ℕ) (x : E) :
    stationaryKernel P U M (t+1) x = P (stationaryKernel P U M t x - U (M t x)) := rfl

theorem follows_chain [Nonempty A] [l.NeBot] {p : ι → ℕ → Letters A} {k m : ℕ} {d D : ℝ}
    {K : Channel (width m) A} {i : ι → ℕ}
    {U : ∀ a j, E →ₗ[ℝ] Hilbert (p a j)} {U₀ : E →ₗ[ℝ] Hilbert q}
    {M : ι → ℕ → ℕ → E →ₗ[ℝ] E} {M₀ : ℕ → E →L[ℝ] E}
    {L : ∀ a, ℕ → ∀ j, E →ₗ[ℝ] Hilbert (p a j)}
    (hh : ∀ a j, Homogeneous (p a j)) (hq : Homogeneous q)
    (h₀ : ∀ a j S x, 0 < entries (p a j) S x) (h₁ : ∀ S x, 0 < entries q S x)
    (hK : K.push q = q) (hk : 1 ≤ k) (hd : 0 < d)
    (hword : ∀ t, Words l (fun a => p a (i a+t)) q)
    (hu : ∀ t x, Follows l (fun a => p a (i a+t)) q
      (fun a => U a (i a+t) (Pi.single x 1)) (U₀ (Pi.single x 1)))
    (hM : ∀ t x, Tendsto (fun a => M a (i a) (i a+t+1) (Pi.single x 1)) l
      (𝓝 (M₀ t (Pi.single x 1))))
    (hf : ∀ t x, ∀ᶠ a in l, Decays (p a (i a+t+1)) (2*k) d D
      (canon (h₀ a (i a+t+1)) (L a (i a) (i a+t+1) (Pi.single x 1))))
    {n : ι → ℕ} (hn : ∀ t, ∀ᶠ a in l, i a+t < n a)
    (he : ∀ᶠ a in l, ∃ (hs : ∀ j < n a, K.push (p a j) = p a (j+1))
      (Z : ∀ j, Hilbert (p a j)) (b : ℕ → ℕ → E) (W : ∀ _ j, Hilbert (p a j)),
      Couple.Expansion (hh a) (h₀ a) hs (U a) (M a) (L a) Z b W)
    (t : ℕ) (x : I) :
    Follows l (fun a => p a (i a+t+1)) q (fun a => L a (i a) (i a+t+1) (Pi.single x 1))
      (stationaryKernel (Carrier.advance hq h₁ hK) U₀ M₀ t (Pi.single x 1)) := by
  induction t with
  | zero =>
    rw [kernel_zero]
    refine follows_step (hword 0) (hword 1) (fun a => h₀ a (i a)) (fun a => h₀ a (i a+1))
      h₁ (fun a => hh a (i a)) hq hK hk hd (hf 0 x) ?_ (hu 0 x)
    filter_upwards [he,hn 0] with a ha hi
    obtain ⟨hs,Z,b,W,H⟩ := ha
    exact ⟨hs _ hi,H.first _ hi _⟩
  | succ t ih =>
    rw [kernel_succ]
    refine follows_step (hword (t+1)) (hword (t+2)) (fun a => h₀ a (i a+t+1))
      (fun a => h₀ a (i a+t+2)) h₁ (fun a => hh a (i a+t+1)) hq hK hk hd (hf (t+1) x) ?_
      (ih.sub (follows_linear (hu (t+1)) (hM t x)))
    filter_upwards [he,hn (t+1)] with a ha hi
    obtain ⟨hs,Z,b,W,H⟩ := ha
    exact ⟨hs _ hi,H.next _ _ hi (by omega) _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
