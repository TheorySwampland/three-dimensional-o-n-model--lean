module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Merge

/-! Finite subdivision of an actual joint reference. The smaller
reference matrices may use their own disjoint buffers while the
root conditions on every remaining site in the original window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Loop.Time.Light.Recover
open Equator.Contact.Outer.Multiply.Magnetic
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)

local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {D E : Set ℂ}
    {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

open Multiply.Grid (tiles panels tiles_mono tiles_compact tiles_closed panels_open panels_window
  tiles_window tiles_subset_panels panels_subset_tiles closure_panels_subset_tiles)
open Recovery.Plane.Footprint.Exterior.Grid (Cell inset)
open Product.Rows (Tracks)


variable {K : Set ℂ} {l v w : ℝ} {s : Finset Cell}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

include hS hR he in
set_option maxHeartbeats 1500000 in
theorem subdivision (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0)
    (hm : Cover locals E M)
    (hK : IsCompact K) (hKD : Disjoint (closure D) K)
    (hY : Supported V t K Y) (hmethod : Multiply.Grid.Method realize t K)
    (hl' : 0 < l) (hv' : 0 < v) (hvw : v < w)
    (hs : 2 ≤ s.card) (hsub : tiles l v s ⊆ D)
    (hsmall : ∀ p ∈ s, locals (inset l p v) ≤ M)
    (hP : ∀ q, Tracks ρ β μ π g (sites t alignedPose (panels l v q)))
    (hcover : ∀ q, Tracks ρ β μ π g
      (sites t alignedPose (panels l v q \ tiles l w q)))
    (hZ : Tracks ρ β μ π g (sites t alignedPose (D \ tiles l w s))) :
    Active realize M β t Y (tiles l w s) D := by
  have hY' : Away V t D Y := hY.away hD (by rwa [hK.isClosed.closure_eq])
  have hd (q : Finset Cell) (hq : q ⊆ s) : Disjoint (tiles l v q) K :=
    hKD.mono_left ((tiles_mono _ _ hq).trans (hsub.trans subset_closure))
  have hfg (q : Finset Cell) : closure (tiles l w q) ⊆ panels l v q := by
    rw [(tiles_closed ..).closure_eq]
    exact tiles_subset_panels hvw q
  have split (q : Finset Cell) (hq : q ⊆ s) (hcard : 2 ≤ q.card)
      (B : Set ℂ) (hb : Sweep.Window B) (hB : B ⊆ D) (hpan : panels l v q ⊆ B)
      (hz : Tracks ρ β μ π g (sites t alignedPose (B \ tiles l w q)))
      (ih : ∀ p : Finset Cell, p ⊂ q → p.Nonempty →
        Active realize M β t Y (tiles l w p) (panels l v p)) :
      Active realize M β t Y (tiles l w q) B := by
    obtain ⟨a,b,ha',hb',haq,hbq,hab,hdis,hcut⟩ := hmethod.divide hK hl' hv' hcard (hd q hq)
    have heq : tiles l w q = tiles l w a ∪ tiles l w b := by rw [← Grid.tiles_union,hab]
    rw [heq] at hz ⊢
    have hu' : panels l v a ∪ panels l v b ⊆ B := by rwa [← Grid.panels_union,hab]
    have hd' := (Grid.tiles_disjoint (l := l) hv' hdis).mono
      (panels_subset_tiles ..) (panels_subset_tiles ..)
    exact merge r hS hR hu hv ht he hi hb ho ((closure_mono hB).trans hDE)
      hsep hm (tiles_window ..) (tiles_window ..) (panels_window ..) (panels_window ..)
      (panels_open l v a) (panels_open l v b) (hfg a) (hfg b) hd' hu'
      (panels_subset_tiles ..) (panels_subset_tiles ..) hcut hY (hY'.mono hB)
      (hP a) (hP b) (hcover a) (hcover b) hz (ih a haq ha') (ih b hbq hb')
  have inner (q : Finset Cell) (hq : q ⊆ s) (hnq : q.Nonempty) :
      Active realize M β t Y (tiles l w q) (panels l v q) := by
    induction q using Finset.strongInductionOn with
    | _ q ih =>
      by_cases nh : 2 ≤ q.card
      · refine split q hq nh _ (panels_window ..)
          ((panels_subset_tiles ..).trans ((tiles_mono _ _ hq).trans hsub))
          Subset.rfl (hcover q) ?_
        exact fun p hp hnp => ih p hp (hp.1.trans hq) hnp
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp
        (show q.card = 1 from by have := Finset.card_pos.mpr hnq; omega)
      have hsplit := hmethod.single hK hl' hv' (hd _ hq)
      have hcov := panels_subset_tiles l v {p}
      rw [Grid.tiles_singleton] at hsplit hcov
      exact single (β := β) hu hv ht (panels_window ..) (tiles_subset_panels hvw _) hcov
        (hsmall p (hq (Finset.mem_singleton_self _))) hY hsplit
  exact split s (Finset.Subset.refl _) hs D hD Subset.rfl
    ((panels_subset_tiles ..).trans hsub) hZ (fun q hq => inner q hq.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
