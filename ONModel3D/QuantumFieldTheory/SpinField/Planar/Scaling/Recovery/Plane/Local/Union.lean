module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Information
import Mathlib.Order.Filter.Finite

/-! A finite disjoint family of closed planar rectangles admits a common
decreasing exterior basis whose member boxes have disjoint closures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Local.Union

open Critical Filter QFTInfra.Foundation Scaling Set
open Footprint (planeLift)
open Strong.Magnetic (info info_mono)
open scoped Topology

variable {I : Type} {z w : I → ℂ}

def patch (z w : I → ℂ) : Set ℂ := ⋃ b, rectangle (z b) (w b)

theorem neighborhoods_eq (hre : ∀ b, (z b).re ≤ (w b).re)
    (him : ∀ b, (z b).im ≤ (w b).im) (n : ℕ) :
    (⋃ b, neighborhood (z b) (w b) n) = Metric.thickening (width n) (planeLift '' patch z w) := by
  rw [patch,Set.image_iUnion,Metric.thickening_iUnion]
  exact iUnion_congr fun b => neighborhood_eq (hre b) (him b) n

private theorem lift_injective : Function.Injective planeLift := by
  intro x y h
  exact Complex.ext (by simpa [planeLift] using congrFun h (1 : Fin 3))
    (by simpa [planeLift] using congrFun h (2 : Fin 3))

theorem exists_disjoint [Finite I] (hre : ∀ b, (z b).re ≤ (w b).re)
    (him : ∀ b, (z b).im ≤ (w b).im)
    (hd : Pairwise fun b c => Disjoint (rectangle (z b) (w b)) (rectangle (z c) (w c))) :
    ∃ n₀ : ℕ, ∀ n : ℕ, Pairwise fun b c =>
      Disjoint (closure (neighborhood (z b) (w b) (n+n₀)))
        (closure (neighborhood (z c) (w c) (n+n₀))) := by
  let K (b : I) := planeLift '' rectangle (z b) (w b)
  have hc (b : I) : IsCompact (K b) := by
    change IsCompact (planeLift '' rectangle (z b) (w b))
    rw [image_rectangle]
    exact isCompact_Icc
  have hp (b c : I) : ∀ᶠ n : ℕ in atTop, b ≠ c →
      Disjoint (closure (neighborhood (z b) (w b) n))
        (closure (neighborhood (z c) (w c) n)) := by
    by_cases hbc : b = c
    · exact Eventually.of_forall fun _ h => (h hbc).elim
    obtain ⟨d,hd',h⟩ := (disjoint_image_of_injective lift_injective (hd hbc)).exists_cthickenings
      (hc b) (hc c).isClosed
    filter_upwards [width_tendsto.eventually_lt_const hd'] with n hn _
    rw [neighborhood_eq (hre b) (him b),neighborhood_eq (hre c) (him c)]
    exact h.mono
      ((Metric.closure_thickening_subset_cthickening _ _).trans (Metric.cthickening_mono hn.le _))
      ((Metric.closure_thickening_subset_cthickening _ _).trans (Metric.cthickening_mono hn.le _))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (eventually_all.mpr fun b => eventually_all.mpr (hp b))
  exact ⟨n₀,fun n b c hbc => hn₀ (n+n₀) (Nat.le_add_left n₀ n) b c hbc⟩

theorem info_antitone (z w : I → ℂ) (n₀ : ℕ) :
    Antitone fun n => info (⋃ b, neighborhood (z b) (w b) (n+n₀)) := by
  intro i j hij
  exact info_mono (iUnion_mono fun b => neighborhood_antitone (z b) (w b) (Nat.add_le_add_right hij n₀))

theorem germ_eq (hre : ∀ b, (z b).re ≤ (w b).re) (him : ∀ b, (z b).im ≤ (w b).im) (n₀ : ℕ) :
    Separation.Boundary.germ (planeLift '' patch z w) =
      ⨅ n, info (⋃ b, neighborhood (z b) (w b) (n+n₀)) := by
  rw [Separation.Boundary.germ_eq _ (fun n : ℕ => width_pos (n+n₀))
    (width_tendsto.comp (tendsto_add_atTop_nat n₀))]
  exact iInf_congr fun n => congrArg info (neighborhoods_eq hre him (n+n₀)).symm

variable {ι : Type*} {l : Filter ι} {a : ι → Spacing} {A : ι → Set Site} {e : ι → ℝ}

theorem eventually_sites (hre : ∀ b, (z b).re ≤ (w b).re) (him : ∀ b, (z b).im ≤ (w b).im)
    (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ patch z w, dist (location (a i) x) (planeLift y) ≤ e i)
    (n : ℕ) :
    ∀ᶠ i in l, A i ⊆ ⋃ b, location (a i) ⁻¹' neighborhood (z b) (w b) n := by
  filter_upwards [hA,he.eventually_lt_const (width_pos n)] with i hi he'
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hi x hx
  rw [← preimage_iUnion,neighborhoods_eq hre him]
  exact Metric.mem_thickening_iff.mpr ⟨planeLift y,mem_image_of_mem planeLift hy,hxy.trans_lt he'⟩

theorem eventually_information (hre : ∀ b, (z b).re ≤ (w b).re) (him : ∀ b, (z b).im ≤ (w b).im)
    (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ patch z w, dist (location (a i) x) (planeLift y) ≤ e i)
    (n : ℕ) :
    ∀ᶠ i in l, Cell.information (A i) ≤
      ⨆ b, Cell.information (location (a i) ⁻¹' neighborhood (z b) (w b) n) := by
  refine (eventually_sites hre him he hA n).mono fun i hi => ?_
  rw [Block.Union.information,Cell.information_eq,Cell.information_eq]
  exact StatisticalMechanics.CenterPlane.observed_mono hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Local.Union
end
