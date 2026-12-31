module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior
import Mathlib.Tactic.Positivity

/-! Prepare the spatial score uniformly over corrected kernels.
The polynomial in the prefix screening estimate is absorbed before
the alphabet laws or their receiving vectors are chosen. -/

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

def historyLaw (hp : ∀ S x, 0 < entries p S x) (K : Word A m → Law U) :
    Marginals (Word A m × U) := fun n => tape (blockTable p hp m n) K

omit [Nonempty A] [Nonempty U] in
theorem coherent (hh : Homogeneous p) : Coherent (historyLaw hp K) :=
  fun {_ _ _} hw => history_crop hp hh hw K

def size (s : ℕ) (δ ρ : ℝ) := 1 + (|log δ| + s * |log ρ|)

theorem size_pos (s : ℕ) (δ ρ : ℝ) : 0 < size s δ ρ := by
  unfold size
  positivity

theorem charge_prices (s : ℕ) (hρ : 0 < ρ) (hd : 0 < d) (hD : 0 ≤ D) :
    ∃ E ≥ (0:ℝ), ∀ L : ℕ,
      s*(ρ⁻¹*(D*(1+(L:ℝ))^3*exp (-(d*L)))) ≤ E*exp (-(d/2*L)) := by
  obtain ⟨V,hV,hv⟩ := power_decay 3 hd
  refine ⟨s*ρ⁻¹*D*V,by positivity,fun L => ?_⟩
  have he := mul_le_mul_of_nonneg_left (hv L (Nat.cast_nonneg _))
    (show (0:ℝ) ≤ s*ρ⁻¹*D by positivity)
  simpa only [mul_assoc] using he

theorem raw (hh : Homogeneous p) (hl : Disclosure (b ∘ Prod.snd) l)
    (hκ : 0 < κ) (hf : Lower p κ) (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (hs : ∀ L, L₀ ≤ L → Screen hp K b l j L (D*(1+(L:ℝ))^3*exp (-(d*L))))
    (he : ∀ L : ℕ, l.length*((Tile.floor A U m κ δ)⁻¹*(D*(1+(L:ℝ))^3*exp (-(d*L)))) ≤
      E*exp (-(d/2*L))) :
    Tails (historyLaw hp K) (charge hp K l j) (size l.length δ (Tile.floor A U m κ δ))
      (d/2) E L₀ where
  bounded n x := (uniform_charge hp hh hl hκ hf hδ hK j n x).trans
    (le_add_of_nonneg_left zero_le_one)
  small a ha _ hn := (charge_error hp hh hl hκ hf hδ hK (hs a ha) hn).trans (he a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
