module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Merge

/-! Finite subdivision of an actual joint reference. The smaller
reference matrices may use their own disjoint buffers while the
root conditions on every remaining site in the original window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Plane (block)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Contact (sampledInformation)
open Rows (varying)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {D E : Set ℂ}

open Grid (tiles panels tiles_mono tiles_compact tiles_closed panels_open panels_window
  tiles_window tiles_subset_panels panels_subset_tiles closure_panels_subset_tiles)
open Recovery.Plane.Footprint.Exterior.Grid (Cell inset)
open Rows (Tracks)
open Loop.Time.Light.Plane (localNet_mono)

variable {K : Set ℂ} {l v w : ℝ} {s : Finset Cell}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

include hS ha hl hn he in
set_option maxHeartbeats 1500000 in
theorem subdivision (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0)
    (hm : Cover locals E M)
    (hK : IsCompact K) (hKD : Disjoint (closure D) K)
    (hY : Supported V t K Y) (hmethod : Grid.Method realize t K)
    (hl' : 0 < l) (hv' : 0 < v) (hvw : v < w)
    (hs : 2 ≤ s.card) (hsub : tiles l v s ⊆ D)
    (hsmall : ∀ p ∈ s, locals (inset l p v) ≤ M)
    (hP : ∀ q, Tracks ρ ν μ π g (sites t alignedPose (panels l v q)))
    (hR : ∀ q, Tracks ρ ν μ π g
      (sites t alignedPose (panels l v q \ tiles l w q)))
    (hZ : Tracks ρ ν μ π g (sites t alignedPose (D \ tiles l w s))) :
    Active realize M ν t Y (tiles l w s) D := by
  have hY' : Away V t D Y := hY.away hD (by rwa [hK.isClosed.closure_eq])
  have hd (q : Finset Cell) (hq : q ⊆ s) : Disjoint (tiles l v q) K :=
    hKD.mono_left ((tiles_mono _ _ hq).trans (hsub.trans subset_closure))
  have hfg (q : Finset Cell) : closure (tiles l w q) ⊆ panels l v q := by
    rw [(tiles_closed ..).closure_eq]
    exact tiles_subset_panels hvw q
  have split (q : Finset Cell) (hq : q ⊆ s) (hcard : 2 ≤ q.card)
      (B : Set ℂ) (hb : Sweep.Window B) (hB : B ⊆ D) (hpan : panels l v q ⊆ B)
      (hz : Tracks ρ ν μ π g (sites t alignedPose (B \ tiles l w q)))
      (ih : ∀ p : Finset Cell, p ⊂ q → p.Nonempty →
        Active realize M ν t Y (tiles l w p) (panels l v p)) :
      Active realize M ν t Y (tiles l w q) B := by
    obtain ⟨a,b,ha',hb',haq,hbq,hab,hdis,hcut⟩ := hmethod.divide hK hl' hv' hcard (hd q hq)
    have heq : tiles l w q = tiles l w a ∪ tiles l w b := by rw [← Grid.tiles_union,hab]
    rw [heq] at hz ⊢
    have hu' : panels l v a ∪ panels l v b ⊆ B := by rwa [← Grid.panels_union,hab]
    have hd' := (Grid.tiles_disjoint (l := l) hv' hdis).mono
      (panels_subset_tiles ..) (panels_subset_tiles ..)
    exact merge r hν hS ha hl hn hu hv ht he hi hb ho ((closure_mono hB).trans hDE)
      hsep hm (tiles_window ..) (tiles_window ..) (panels_window ..) (panels_window ..)
      (panels_open l v a) (panels_open l v b) (hfg a) (hfg b) hd' hu'
      (panels_subset_tiles ..) (panels_subset_tiles ..) hcut hY (hY'.mono hB)
      (hP a) (hP b) (hR a) (hR b) hz (ih a haq ha') (ih b hbq hb')
  have inner (q : Finset Cell) (hq : q ⊆ s) (hnq : q.Nonempty) :
      Active realize M ν t Y (tiles l w q) (panels l v q) := by
    induction q using Finset.strongInductionOn with
    | _ q ih =>
      by_cases nh : 2 ≤ q.card
      · refine split q hq nh _ (panels_window ..)
          ((panels_subset_tiles ..).trans ((tiles_mono _ _ hq).trans hsub))
          Subset.rfl (hR q) ?_
        exact fun p hp hnp => ih p hp (hp.1.trans hq) hnp
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp
        (show q.card = 1 from by have := Finset.card_pos.mpr hnq; omega)
      have hsplit := hmethod.single hK hl' hv' (hd _ hq)
      have hcov := panels_subset_tiles l v {p}
      rw [Grid.tiles_singleton] at hsplit hcov
      exact single hν hu hv ht (panels_window ..) (tiles_subset_panels hvw _) hcov
        (hsmall p (hq (Finset.mem_singleton_self _))) hY hsplit
  exact split s (Finset.Subset.refl _) hs D hD Subset.rfl
    ((panels_subset_tiles ..).trans hsub) hZ (fun q hq => inner q hq.1)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
