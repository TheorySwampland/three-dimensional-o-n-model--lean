module

public import ONModel3D.Definition
import Mathlib.Tactic.Linarith

/-! An averaged reading order only needs the law of the predecessor set
at each site. The finite expectations commute with restriction and translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset
open scoped Classical

/-- A common law of the earlier sites at each finite reading. -/
structure Schedule where
  mean : Finset Site → Site → (Finset Site → ℝ) →ₗ[ℝ] ℝ
  unit : ∀ {V : Finset Site} {v : Site}, v ∈ V → mean V v (fun _ => 1) = 1
  positive : ∀ {V : Finset Site} {v : Site} {f : Finset Site → ℝ}, v ∈ V →
    (∀ S, S ⊆ V → v ∉ S → 0 ≤ f S) → 0 ≤ mean V v f
  restrict : ∀ {W V : Finset Site} {v}, v ∈ W → W ⊆ V → ∀ f : Finset Site → ℝ,
    mean V v (fun S => f (S ∩ W)) = mean W v f
  translate : ∀ {V : Finset Site} {v : Site}, v ∈ V → ∀ (z : Site) (f : Finset Site → ℝ),
    mean (V.map (Equiv.addLeft z).toEmbedding) (z+v) f =
      mean V v (fun S => f (S.map (Equiv.addLeft z).toEmbedding))
  telescope : ∀ (V : Finset Site) (H : Finset Site → ℝ),
    ∑ v ∈ V, mean V v (fun S => H S - H (insert v S)) = H ∅ - H V

namespace Schedule

variable (μ : Schedule) {V : Finset Site} {v : Site} {f g : Finset Site → ℝ}

theorem const (hv : v ∈ V) (a : ℝ) : μ.mean V v (fun _ => a) = a := by
  have he := map_smul (μ.mean V v) a (fun _ => (1:ℝ))
  rw [μ.unit hv] at he
  simpa only [Pi.smul_def,smul_eq_mul,mul_one] using he

theorem mono (hv : v ∈ V) (h : ∀ S, S ⊆ V → v ∉ S → f S ≤ g S) :
    μ.mean V v f ≤ μ.mean V v g := by
  have he : 0 ≤ μ.mean V v (g-f) := μ.positive hv fun S hS hs => sub_nonneg.mpr (h S hS hs)
  rwa [map_sub,sub_nonneg] at he

theorem congr (hv : v ∈ V) (h : ∀ S, S ⊆ V → v ∉ S → f S = g S) :
    μ.mean V v f = μ.mean V v g :=
  le_antisymm (μ.mono hv fun S hS hs => (h S hS hs).le)
    (μ.mono hv fun S hS hs => (h S hS hs).ge)

theorem bound {M : ℝ} (hv : v ∈ V) (h : ∀ S, S ⊆ V → v ∉ S → |f S| ≤ M) :
    |μ.mean V v f| ≤ M := by
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← μ.const hv (-M)]
    exact μ.mono hv fun S hS hs => (abs_le.mp (h S hS hs)).1
  rw [← μ.const hv M]
  exact μ.mono hv fun S hS hs => (abs_le.mp (h S hS hs)).2

def prob (μ : Schedule) (V : Finset Site) (v : Site) (S : Finset Site) :=
  μ.mean V v (fun T => if T = S then 1 else 0)

def Possible (μ : Schedule) (V : Finset Site) (v : Site) (S : Finset Site) : Prop :=
  0 < μ.prob V v S

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
