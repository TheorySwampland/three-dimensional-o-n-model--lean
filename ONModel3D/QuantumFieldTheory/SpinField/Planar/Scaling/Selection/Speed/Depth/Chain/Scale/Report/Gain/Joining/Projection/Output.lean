module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Raw

/-! The predicted private source belongs to the reported Hilbert
space. It shares its finite approximants with the stationary update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
open Real (log)

variable {A B U : Type} {m s n N j k L L₀ : ℕ}
    [Fintype U] [Nonempty U] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ δ c C d D M ρ E : ℝ}
    {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))}
    {hp : ∀ S x, 0 < entries p S x}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}

omit [Nonempty A] [Nonempty U] in
theorem reports (hr : Tile.Reports hp hq H)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g) (n : ℕ) :
    Image (historyLaw hp K n) (Meet.Taylor.table q hq (box n)) (terminal (b ∘ Prod.snd)) := by
  rw [← hr n]
  exact terminal_image hK (blockTable p hp m n)

def source (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U))) (j : ℕ) :=
  prediction (historyLaw hp K) (b ∘ Prod.snd) hq (charge hp K l j)

omit [Nonempty A] [Nonempty U] in
theorem output (hh : Homogeneous p) (hh' : Homogeneous q)
    (hr : Tile.Reports hp hq H)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hM : 0 < M) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d)
    (hk : 2 ≤ k) (hf : Tails (historyLaw hp K) (charge hp K l j) M d D L₀)
    (hs : ∀ {a n N : ℕ} (hn : n ≤ N), 2*a+32 ≤ n →
      Balance.Shield (historyLaw hp K N) (b ∘ Prod.snd) a (box_subset hn) (C*exp (-(c*n)))) :
    ∃ Z, Tendsto (source hp hq K b l j) atTop (𝓝 Z) ∧
      Tier.Slim hq k (slope k c d) (allowance L₀ k M c C d D) Z ∧
      ∀ n : ℕ, NormLE q k (allowance L₀ k M c C d D * exp (-(slope k c d*n)))
        (Z - source hp hq K b l j n) :=
  hf.limit hM hD hc hC hd hk hh' (coherent hh) (reports hr hK) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
