module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Correction.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Realize

/-! The averaged insertions approximate one fixed radial target with a
uniform coefficient bound at all sufficiently large widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Kernel)
open Stress (magneticExtension position)
open Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Gap.Screen.Mode
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Insertion.Radial
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ ε : ℝ}

theorem realize (hν : IsFreeBoundaryState betaChi ν)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hu : ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℕ in atTop,
      (z (mesh r)).val^2 * boxSum ν r ≤ L*(r:ℝ)^3) (p : Target) (he : 0 < ε) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      ∃ P : Monomial r, P.Bound ν p.size C ∧ P.OddBoth ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ b → ‖near K Δ z δ P - mark K Δ p‖ ≤ ε := by
  obtain ⟨b,hb,hclose⟩ := point_close hc p he
  obtain ⟨C,hC,hh⟩ := average_uniform hν hu hb
  refine ⟨C,b,hC,hb,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with r hr hpos
  choose D hs hd hcoef hnear using fun i => hr _ (p.domain.2 i)
  refine ⟨product z p r D hs,product_bound hs hcoef,product_odd p D hs,?_⟩
  intro δ _ hδ
  refine average_close (Finset.univ.filter (Spaced δ))
    (coefficient z (product z p r D hs))
    (fun x => point K Δ (Transport.inner 64) (Transport.innerWeight Δ 64) p.color (locate r x))
    _ (product_nonneg z hs) (product_mass z hs hd) ?_
  intro x hx
  have h₁ := hclose _ (product_close hs hnear hb hx)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,h₁.1⟩
  intro i j hij
  have h₂ := hδ.trans (h₁.2 i j hij)
  change δ ≤ dist (position (mesh r) (x i).val) (position (mesh r) (x j).val) at h₂
  rwa [Transport.site_distance,mesh_val hpos,← div_eq_inv_mul,
    le_div_iff₀ (Nat.cast_pos.mpr hpos)] at h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
