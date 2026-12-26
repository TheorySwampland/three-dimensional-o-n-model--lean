module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Turn
public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Definition
import Mathlib.Tactic

/-! Fixed amplitudes in the finite collection of full spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe

open Filter MeasureTheory
open Mehler (Label)
open Restriction (H)
open Direction (column north)
open Truncation (Space amplitude tail shifted)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {β ρ A : ℝ} {r R : ℕ}

def insertPair (p : Mehler.Index N → ℝ) : Reading.Pair N :=
  (Chart.pack (fun i => p (.inl i), 0), Chart.pack (fun i => p (.inr i), 0))

/-- Place the observed transverse coordinates in the full spin space. -/
def embed (p : Space N S) : Reading.Full N S :=
  (Chart.pack (p.1,0), fun k => (insertPair (p.2 k).1, insertPair (p.2 k).2))

theorem flatten_insertPair (p : Mehler.Index N → ℝ) : Reading.flatten (insertPair p) = p := by
  simp only [Reading.flatten, insertPair, Reading.cut_pack]
  funext i
  cases i <;> rfl

theorem proj_embed (p : Space N S) : Reading.proj (embed p) = p := by
  simp only [Reading.proj, embed, Reading.cut_pack, flatten_insertPair]

theorem continuous_insertPair (N : ℕ+) : Continuous (insertPair (N := N)) :=
  ((Chart.continuous_pack N).comp
    ((continuous_pi fun i => continuous_apply (Sum.inl i : Mehler.Index N)).prodMk continuous_const)).prodMk
    ((Chart.continuous_pack N).comp
      ((continuous_pi fun i => continuous_apply (Sum.inr i : Mehler.Index N)).prodMk continuous_const))

theorem continuous_embed (N : ℕ+) (S : Finset Label) : Continuous (embed (N := N) (S := S)) :=
  ((Chart.continuous_pack N).comp (continuous_fst.prodMk continuous_const)).prodMk <|
    continuous_pi fun k =>
      let h := (continuous_apply k).comp continuous_snd
      ((continuous_insertPair N).comp h.fst).prodMk ((continuous_insertPair N).comp h.snd)

def Weak (N : ℕ+) (β ρ A : ℝ) (r R : ℕ) : Prop :=
  ∀ (S : Finset Label) (f : Reading.Full N S →ᵇ ℝ),
    Tendsto (fun L => ∫ z, f (Reading.Z S A z) * (Affinity.U N L β r z * Affinity.U N L β R z)
      ∂Facing.reference N L β) Shape.widths
    (𝓝 (tail N S r R * ∫ p, f (embed p) * (amplitude ρ r p * amplitude ρ R p)
      ∂Truncation.reference N S))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe
end
