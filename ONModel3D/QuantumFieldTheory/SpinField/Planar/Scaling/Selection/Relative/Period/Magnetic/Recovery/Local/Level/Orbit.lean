module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Conserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Defect


/-! Iterate the unprojected response on the finite ordinary words and preserve both exterior constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}

open Report (vacuum)
open Local.Level (Rows)
open Mark.Orbit (push)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)


variable {a : Spacing} {b : ℝ} (S : Step F u Δ σ m A Θ)
    (K : Reference.Channel (width m) A) (hqu : q ≤ u)
    (hr : Report.Region S.grading u q S.r b)
    (h : Margin F q v u s a) (hq : q < 1/2) (hs : ∀ i, s ≤ ((Full.layout S).scale i).val)
    (V : Values n (Mass F q)) (X : A → Mass F q) (D : Values n (A → Mass F u))

local notation "N₀" => track S K hqu hr X
local notation "U₀" => raw S K (widen hqu S.η ∘ X)

def ordinary : ℕ → Values n (A → Mass F u)
  | 0 => D
  | j+1 => step S.η S.protect hq S.region.small (Full.layout S) h hs V (N₀ j)
      (Full.probability K) (U₀ j) (ordinary j)

local notation "D₀" => ordinary S K hqu hr h hq hs V X D

variable [Nonempty A] {S K V X D}
    (hf : S.weights.Realizes K S.mark S.r) (hc : Letter.Packet.Field.Symmetry.Compatible ρ K)

include hf hc

theorem ordinary_fixed (hx : Color.Coherent ρ X)
    (h₀ : Color.Coherent ρ (widen hqu S.η ∘ X))
    (hd : ∀ j, Color.Coherent ρ (D j)) (hv : ∀ g, Color.act g V = V) (j : ℕ) :
    Full.Center.average ρ (D₀ j) = D₀ j := by
  apply Color.projected
  induction j with
  | zero => exact hd
  | succ j ih =>
    obtain ⟨hu,hy⟩ := Color.track_fixed hqu hr hf hc hx h₀ j
    exact Color.coherent (rows hf hc) S.η S.protect hq S.region.small
      (Full.layout S) h hs _ hy hu hv ih

variable {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (p : Full.Chart S.η P R) (g : Full.Chart S.η Q R) (ht : Initial.Place.Invariant F R)
    (hcl : Seed.Clearance h.blank.window) (hV : Link.Resolves P S.η S.protect hq V)

include p g ht hcl hV

theorem ordinary_sum (hx : ∑ c, X c = vacuum F q S.η)
    (hd : Full.Center.sum D - h.total S.η S.protect hq V ∈ kernel Q) (j : ℕ) :
    Full.Center.sum (D₀ j) - h.total S.η S.protect hq V ∈ kernel Q := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    have hy := track_mass hqu hr hf hc hx j
    have hu : ∑ c, U₀ j c = vacuum F u S.η := by
      rw [← track_eq S K hqu hr]
      simp only [Function.comp_apply,← map_sum,hy]
      exact reprice_vacuum hqu (le_refl S.η.val)
    rw [ordinary]
    exact conserve (rows hf hc) S.protect hq S.region.small (Full.layout S) h hs V (N₀ j)
      p g ht (U₀ j) (D₀ j) (tight S hr h.inner.le h.outer.le) hcl hV hy hu ih

theorem ordinary_defect (hx : Color.Coherent ρ X)
    (h₀ : Color.Coherent ρ (widen hqu S.η ∘ X))
    (hd : ∀ j, Color.Coherent ρ (D j)) (hv : ∀ g, Color.act g V = V)
    (hy : ∑ c, X c = vacuum F q S.η)
    (hD : Full.Center.sum D - h.total S.η S.protect hq V ∈ kernel Q) (j : ℕ) :
    D₀ j - Full.Center.projection ρ (D₀ j) - Full.Center.background
      (h.total S.η S.protect hq V) ∈ letterKernel Q := by
  refine Full.Center.defect ρ ?_ (ordinary_sum hqu hr h hq hs hf hc p g ht hcl hV hy hD j)
  rw [ordinary_fixed hqu hr h hq hs hf hc hx h₀ hd hv j,sub_self]
  exact Submodule.zero_mem _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
