module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Stock
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Log
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Exterior

/-! A common lower bound on the physical field supplies all annuli
between the two test regions in a sufficiently large free graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory Filter StatisticalMechanics
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Sphere.Barrier (volumeEmbedding map_region induced_restrict field_restrict)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Ω : Finset Site}
    {a : Site → ℝ} {R n q N : ℕ} {k K δ : ℝ}

theorem Strong.annulus (h : Strong ν k K R) (hR : 0 < R) (hΩ : Pressure.volume R ⊆ Ω)
    (ha : 0 ≤ a) (hl : ∀ x ∈ Pressure.middle R, K / Report.unit ν R ≤ a x) :
    Annulus Ω a k R := by
  refine ⟨(Pressure.left_subset R).trans hΩ,fun o' => ?_⟩
  let o := Classical.choice (Pressure.volume_nonempty hR)
  let w := part (Pressure.left R) a
  have hw : ∀ x ∈ Pressure.middle R, K / Report.unit ν R ≤ w x := by
    intro x hx
    exact (hl x hx).trans_eq (ite_eq_left (Pressure.middle_subset R hx)).symm
  have hseam : Pressure.seam R ⊆ Pressure.volume R := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨Critical.Cut.box_subset (by omega : 8*R ≤ 128*R) (Finset.mem_sdiff.mp hx).1,
        Angle.wall_disjoint_of_lt (by omega : R/8 < 8*R) x hx⟩
  have hs : ∀ x ∉ Pressure.volume R, w x = 0 :=
    fun x hx => ite_eq_right fun hy => hx (Pressure.left_subset R hy)
  have he : graph o' (Pressure.left R) a =
      fun z => Pressure.source o w (z ∘ volumeEmbedding hΩ) := by
    funext z
    change induced betaChi o' (Pressure.left R) z * Pressure.field w z =
      induced betaChi o (Pressure.left R) (z ∘ volumeEmbedding hΩ) *
        Pressure.field w (z ∘ volumeEmbedding hΩ)
    rw [induced_restrict hΩ (Pressure.left_subset R) betaChi o' o,field_restrict hΩ hs]
  rw [he,← map_region hΩ (Pressure.inner_subset R),← map_region hΩ hseam]
  unfold Pressure.Aligned
  rw [← Finset.map_union,Period.Local.integral_restrict]
  simp only [Period.Local.pinned_restrict]
  exact h w (part_nonneg _ ha) hw o

theorem stack (hν : IsFreeBoundaryState betaChi ν) (hN : 0 < N) (hq : 0 < q) (hK : 0 < K)
    (h : K * (Report.unit ν N)⁻¹ ≤ q * δ)
    (hg : ∀ L, q*N ≤ L → L ≤ 64 * radius (q*N) n → Strong ν k K L)
    (ha : 0 ≤ a) (hl : ∀ x ∈ box (1024 * radius (q*N) n) \ box (2*(q*N)), δ ≤ a x) :
    ∀ᶠ Ω : Finset Site in atTop, Stack Ω a k (q*N) n := by
  filter_upwards [eventually_ge_atTop (box (128*(64 * radius (q*N) n)))] with Ω hΩ L hL hL'
  refine (hg L hL hL').annulus ((Nat.mul_pos hq hN).trans_le hL)
    (Finset.sdiff_subset.trans ((Critical.Cut.box_subset (by omega)).trans hΩ)) ha ?_
  intro x hx
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
  exact (ceiling_le hν hN hK hq h hL).trans (hl _ (Finset.mem_sdiff.mpr
    ⟨Critical.Cut.box_subset (by omega) hm,fun he => hn (Critical.Cut.box_subset (by omega) he)⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
