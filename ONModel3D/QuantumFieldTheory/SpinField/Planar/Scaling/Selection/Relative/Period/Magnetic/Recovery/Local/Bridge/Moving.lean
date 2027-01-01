module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Bridge.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Shadow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Measured


/-! Compare the normalized physical words to the moving analytic branch simultaneously in all low and high jet coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge

open Network Network.Flow Finset Filter
open Flow.Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Group3 Signed bits)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] [Nonempty A]
    {F : Network.Flow.Frame κ} {q v u s b γ : ℝ} {η : Wide} {n : ℕ}
    {a : Critical.Spacing} {H : Family → Jet ℂ (n+1)}
    {D : Word.Data n} {P : Family → Jet ℂ n} {Q : Probes n F u}
    {ρ : Group3 →* Equiv.Perm A} {Θ : Type} [Fintype Θ] {m : ℕ} {Δ σ b' : ℝ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)
open Full.Step (Control depthJet compressed localJet normalized)
open Iterate (along run)
open Level (track raw ordinary)

set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {M M' : ℕ}
    {hn : n ≤ M} {hn' : n+1 ≤ M'}
    {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {ψ' : QuotientRing ι Z M' →ₐ[ℝ] RealJet (n+1)}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → A → Mass F u} {Y B : A → Mass F u}
    (C : Full.Step.Control S K ρ hn ψ o y) (C' : Full.Step.Control S K ρ hn' ψ' o y)
    (G : Report.Region S.grading u q S.r b') (hb : 1 < b')
    (hu : S.Branch (Magnetic.Initial.Orbit.project ρ) Y U)
    (hs : Stable S (Magnetic.Initial.Orbit.project ρ) Y B U)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (h : Seed.Aperture F q v u s b a) (V : Values n (Mass F q))
    (h₁ : ∀ i, s ≤ ((Full.layout S).scale i).val) (hs₀ : s ≤ 1)
    (w : Letter.Pattern A) (L : Module.Dual ℝ (Jet ℂ n))

local notation "hq" => h.margin.inner.trans (h.margin.outer.trans S.region.small)
local notation "hqu" => le_of_lt (h.margin.inner.trans h.margin.outer)
local notation "P₀" => exteriorRead hn ψ S.protect hq S.η o y
local notation "P₁" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "P₂" => exteriorRead hn' ψ' S.protect S.region.small S.η o y
local notation "R" => Full.printed ψ S.η o y
local notation "R'" => Full.printed ψ' S.η o y
local notation "Ω" => openTest hn ψ S.protect S.region.small S.η o y
local notation "F₀" => run (along (S.action (Magnetic.Initial.Orbit.project ρ)) y) B
local notation "T₀" => h.margin.total S.η S.protect hq V
local notation "C₀" => C.measured G hu hs hz h.margin V h₁ hs₀ w L
local notation "G₀" => (fun j => Full.derivative S K hn ψ (F₀ j))
local notation "G₁" => (fun j => compressed S ρ hn ψ y (F₀ j))

variable {X : A → Mass F q} {D₀ : Values n (A → Mass F u)}
    (hX : normalized ρ S.η X) (hB : normalized ρ S.η B)
    (hw : widen (le_of_lt (h.margin.inner.trans h.margin.outer)) S.η ∘ X = B)
    (hr : Word.Rule F (Full.printed ψ S.η o y) (Full.printed ψ' S.η o y) D) (hV : Word.Recognizes (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) D V)
    (hf : ∀ g, Color.act g V = V) (hR : Link.Resolves (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) S.η S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) V)
    (hi : Initial ρ v (Full.printed ψ S.η o y) (exteriorRead hn ψ S.protect S.region.small S.η o y) D S.η X (h.margin.total S.η S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) V) D₀)

local notation "N₀" => track S K hqu G X
local notation "D₁" => ordinary S K hqu G h.margin hq h₁ V X D₀
local notation "W₀" => depthJet S G ρ hn ψ y B X
local notation "W₁" => (fun j => expand hn ψ (F₀ j))
local notation "W₂" => (fun j => expand hn' ψ' (F₀ j))
local notation "A₀" => (fun j => h.margin.forcing S.η S.protect hq V (W₀ j)
  (Full.layout S) h₁ (Full.probability K))
local notation "E₀" => Limit.orbit C₀ G₀ G₁ A₀ D₀

include C hB hw in
omit [Nonempty A] in
theorem width_eq (j : ℕ) :
    W₁ j - Power.pure 1 (widen hqu S.η ∘ N₀ j) ∈ letterKernel P₁ := by
  have he := C.equivalent hB j
  rw [expand_const] at he
  rw [Level.track_eq,hw]
  exact he

include C' hB hw in
omit [Nonempty A] in
theorem high_eq (j : ℕ) :
    W₂ j - Power.pure 1 (widen hqu S.η ∘ N₀ j) ∈ letterKernel P₂ := by
  have he := C'.equivalent hB j
  rw [expand_const] at he
  rw [Level.track_eq,hw]
  exact he

include C hb hB hw in
omit [Nonempty A] in
theorem depth_eq (j : ℕ) :
    W₀ j - Power.pure 1 (N₀ j) ∈ letterKernel P₀ := by
  have he := C.depth_equivalent G hqu hb hB hw j
  rw [expand_const] at he
  exact he

include C hB hw hX hf hR hi hb

theorem shadow (j : ℕ) :
    E₀ j - D₁ j ∈ letterKernel P₁ ∧
      E₀ j - Full.Center.projection ρ (E₀ j) - Full.Center.background T₀ ∈ letterKernel P₁ := by
  have p := C.chartAt hq
  have p' := C.chartAt S.region.small
  refine Limit.shadow (x := D₁) (C.measured_approach G hu hs hB hz h.margin V h₁ hs₀ w L X)
    (fun _ h => Full.projection_mem p' C.signs S.protect ρ h) ?_ ?_ ?_ j
  · change D₀ - D₀ ∈ letterKernel P₁
    rw [sub_self]
    exact Submodule.zero_mem _
  · intro t
    have he : Color.Coherent ρ (widen hqu S.η ∘ X) := by
      rw [hw]
      exact (Color.coherent_iff _).mpr hB.2
    exact Level.ordinary_defect hqu G h.margin hq h₁ C.realizes C.compatible p p'
      C.invariant h.blank hR ((Color.coherent_iff _).mpr hX.2) he hi.fixed hf hX.1
      (by rw [hi.total,sub_self]; exact Submodule.zero_mem _) t
  intro t
  refine Level.recurrence S K hqu G h.margin hq h₁ V X D₀ hn ψ p p' C.invariant t
    (C.depth_equivalent G hqu hb hB hw t) ?_
  rw [hw]
  exact C.equivalent_derivative hB t (D₁ t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge
end
