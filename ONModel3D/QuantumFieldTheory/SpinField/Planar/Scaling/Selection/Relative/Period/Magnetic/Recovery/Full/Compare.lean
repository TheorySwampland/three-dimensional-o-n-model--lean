module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Padded

/-! Compare an arbitrary Fourier mode with its padded private product on a moving chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
    (s : Active m S.r) (j : Fin s.val.card → Mode A)
local notation "I" => Fin s.val.card
local notation "E" => (A → Mass F u)

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    {M : ℕ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {y : (ι → ℝ) → Table.Map F.Tone} {U : (ι → ℝ) → A → Mass F u}
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = S.op.base) (hu : AnalyticAt ℝ U 0)

include hu

omit [DecidableEq ι] in
theorem grid_analytic (η : Wide) :
    AnalyticAt ℝ (fun z => (grid S H).product η S.protect S.region.small
      (bundle S (U z) s j)) 0 :=
  ((grid S H).product η S.protect S.region.small).analyticAt.comp
    (AnalyticAt.pi (bundle_analytic S s j hu))

theorem grid_pair (h : Chart η Q R) (hi : Invariant F R)
    (ht : ∀ᶠ z in 𝓝 0, ∑ a, U z a = Report.vacuum F u η) :
    expand hn ψ (fun z => (grid S H).product η S.protect S.region.small
        (bundle S (U z) s j)) -
      productAt S H s j hn ψ y (expand hn ψ U) η ∅ ∈ kernel Q := by
  rw [← Local.multiply_expand hn ψ _ _ (bundle_analytic S s j hu),
    bundle_data S s j hn ψ (y := y) hu ht,productAt,first_stage,mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero]
  exact Pad.padded (index_inj s) (grid S H) (baseAt S H s)
    (site_center S H s) (site_scale S H s) S.protect S.region.small h hi ho _

include hy hy₀

omit [DecidableEq ι] in
theorem top_analytic (η : Wide) :
    AnalyticAt ℝ (fun z => (topAt S H s j).product η S.protect S.region.small
      (fun i => S.combined (y z) (U z) (S.depth s j i) (j i))) 0 :=
  (topAt S H s j).analytic_product η S.protect S.region.small
    (p := fun i z => S.combined (y z) (U z) (S.depth s j i) (j i))
    (fun i => combined_analytic S hy hy₀ hu (S.depth s j i) (j i))

theorem top_eq (η : Wide) :
    expand hn ψ (fun z => (topAt S H s j).product η S.protect S.region.small
      (fun i => S.combined (y z) (U z) (S.depth s j i) (j i))) =
      productAt S H s j hn ψ y (expand hn ψ U) η univ := by
  let x := fun i z => S.combined (y z) (U z) (S.depth s j i) (j i)
  have hx (i : I) : AnalyticAt ℝ (x i) 0 := combined_analytic S hy hy₀ hu _ _
  rw [← Local.multiply_expand hn ψ _ x hx,productAt,last_stage]
  refine congrArg (multiply n _) (funext fun i => ?_)
  rw [dataAt,Initial.Step.all_level]
  exact combined_eq S hn ψ hy hy₀ hu _ _

theorem compare {r : Room F u η γ} (h : Chart η P R) (g : Chart η Q R)
    (hr : Invariant F R) (hb : 1 < b) (hs : Substitute hn ψ S.op y r P)
    (hv : ∀ i, Mark.Orbit.project (colors S (expand hn ψ U) i) = colors S (expand hn ψ U) i)
    (ht : ∀ᶠ z in 𝓝 0, ∑ a, U z a = Report.vacuum F u η) :
    expand hn ψ (fun z => (grid S H).product η S.protect S.region.small
        (bundle S (U z) s j)) -
      expand hn ψ (fun z => (topAt S H s j).product η S.protect S.region.small
        (fun i => S.combined (y z) (U z) (S.depth s j i) (j i))) ∈ kernel Q := by
  rw [top_eq S H s j hn ψ hy hy₀ hu]
  have hh := (kernel Q).add_mem (grid_pair S H s j hn ψ (y := y) hu g hr ht)
    (telescope S H s j (expand hn ψ U) h g hr hb hs hv)
  rwa [sub_add_sub_cancel] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
