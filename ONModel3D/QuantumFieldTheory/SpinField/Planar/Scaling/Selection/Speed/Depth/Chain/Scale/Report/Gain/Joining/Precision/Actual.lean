module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Table
import Mathlib.Tactic.Positivity

/-! The finite partition evaluates the weighted experiment on the
same path that defines every layer of the process. Only its empty
history needs a separate convergence statement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Filter Finset Reference Carrier Growth
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Shield.Frontier.Letter (Register)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Topology Classical

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m L M : ℕ} {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {η C F : ℝ} {q₀ : Letters B} {hq : Trace.Strict q₀} {X : Type}

def sample (e : Experiment B m) (i : ℕ) (S : Finset Site) (g : (↥S → B) → ℝ) :=
  ∑ w, e.mass w * g (S.restrict (e.read i w))

def Actual (X : Type) (l : Filter ι) (E₀ : ι → Experiment B m)
    (hq : Trace.Strict q₀) (L M : ℕ) (η C F : ℝ) : Prop :=
  ∀ i : ℕ, ∀ S : Finset Site, S.Nonempty →
    (S.card:ℝ)*(((width m:ℝ)^M)⁻¹)^i ≤ η →
    ∀ g : (↥S → B) → ℝ, (∀ z, |g z| ≤ 1) →
      ∃ z : ι → ℝ, Tendsto z l (𝓝 ((table q₀ hq S).mean g)) ∧
        ∀ᶠ j in l, ∃ n : ℕ, ∃ R : Register X, (∑ k ∈ range n, (R.stops k).card) ≤ S.card ∧
          Layer F L n (schedule C ((((width m:ℝ)^M)⁻¹)^i)) 0 R (sample (E₀ j) i S g) (z j)

variable [Nonempty B] [l.NeBot] {U : Type} [Fintype U]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {q : ℕ → Letters B} {u : ∀ j, ℕ → (E₀ j).State → Site → U}
    {β : Group3 →* Equiv.Perm B} {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {N : ℕ} {D₀ κ : ℝ} {c : Calibration.Series β hc N D₀}

theorem Actual.retained (h : Actual X l E₀ hq L M η C F) (hp : Private.Path l E₀ t u c q κ)
    (hC : 0 ≤ C) (hη : 0 < η) (ht : 2*L*C*η ≤ 1) :
    Local hp.strict hq (width m) M η F := by
  intro i S hS hs
  have hw : 0 < (width m:ℝ) := by exact_mod_cast (show 0 < width m by unfold width; omega)
  apply retained_of_layers (l := l) X (card_pos.mpr hS) hC (by positivity) hη ht
  intro g hg
  obtain ⟨z,hz,he⟩ := h i S hS hs g hg
  exact ⟨_,z,hp.cylinder i S g,hz,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
