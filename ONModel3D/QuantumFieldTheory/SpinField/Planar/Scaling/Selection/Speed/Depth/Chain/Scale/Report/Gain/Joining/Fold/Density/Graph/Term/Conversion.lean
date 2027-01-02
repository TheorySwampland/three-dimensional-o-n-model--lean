module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Price
import Mathlib.Tactic.Ring

/-! Two choices of temporal discount yield the very same physical reading at each signed period. This includes the zero slots between successive long steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning Weight)
open Flow.Room (tag)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled} {α : Wide}

open Fold.Time (Timed Placed)
variable {r r' : ℕ} {ι : Type} [Fintype ι] {o : F.Tables}
    {τ σ : ℝ} {j : ℤ} {T : F.Tables} {c : Fin r'}
    {E₀ E : ι → F.Quantity o (Frame.Place r)} {Y₀ Y : F.Quantity o (Frame.Place r')}
    {K : F.Quantity o (Pair F)}
    {d e : Sphere → ℝ} {u : ι → ℝ} {k : ι → Fin r}
    {h₀ : ∀ i, Placed τ (E₀ i)} {h : ∀ i, Placed τ (E i)}
    {g₀ : Placed σ Y₀} {g : Placed σ Y}

theorem price_eq (hτ : 0 < τ) (hσ : 0 < σ) (k : ℕ) (a j : ℤ) (x : ℝ) :
    τ^j.natAbs * (τ^a.natAbs)⁻¹ * (Time.price k τ a j * x) =
      σ^j.natAbs * (σ^a.natAbs)⁻¹ * (Time.price k σ a j * x) := by
  rw [Time.price,Time.price]
  split
  · rw [Time.recover_factor hτ,Time.recover_factor hσ]
  rw [zero_mul,mul_zero,mul_zero]

def phaseWeight (F : Frame κ) (τ : ℝ) (j : ℤ) (q : Sphere) :=
  τ^j.natAbs * (τ^(F.octave q.2.val).natAbs)⁻¹

theorem insertion_eq (S : F.Quantity o (Fin F.ends.count × Fin r))
    (hS : S.weight = Weight.one)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h₁ : (1/2:ℝ) ≤ τ^F.long)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (h₂ : (1/2:ℝ) ≤ σ^F.long)
    (T : F.Tables) (α : Wide) (j : ℤ) (k : Fin r) (p : Hulled) :
    phaseWeight F τ j p.2 * row (Time.insertion S hS hτ h₁) T α j k p =
      phaseWeight F σ j p.2 * row (Time.insertion S hS hσ h₂) T α j k p :=
  price_eq hτ.1 hσ.1 F.long (F.octave p.2.2.val) j
    ((Time.openedArm S hS).map T (α,place p k,Time.back F.long (F.octave p.2.2.val) j))

open Time (Margin extent)
open Real (exp)
variable {δ : ℝ}

theorem Projects.discounted (ha : Projects T α j (phaseWeight F (Time.discount F (δ/2)) j)
    (phaseWeight F (Time.discount F δ) j) u k c h g) (p : Hulled) :
    ∑ i, ((Time.discount F (δ/2))^j.natAbs * (pay F δ p *
        row (h i) T α j (k i) p)) * u i =
      (Time.discount F δ)^j.natAbs * (compensate F δ p * row g T α j c p) := by
  have hb := congrArg (exp (-(δ * extent F p)) * ·) (ha p)
  rw [Finset.mul_sum] at hb
  refine Eq.trans (b := ∑ i, exp (-(δ * extent F p)) *
    (phaseWeight F (Time.discount F (δ/2)) j p.2 * row (h i) T α j (k i) p * u i))
      (Finset.sum_congr rfl fun i _ => ?_) (hb.trans ?_)
  · rw [pay_eq,phaseWeight]
    ring
  rw [compensate,phaseWeight]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
