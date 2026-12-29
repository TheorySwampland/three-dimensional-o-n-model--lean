module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Clipping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Cut
import Mathlib.Tactic.Positivity

/-! Take the free volume limit before using the fixed-depth price.
Any remote observable can be costed by its absolute first moment after
cutting the inner cube out of the same finite thermal graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

variable {β B C D M E p : ℝ} {j n : ℕ} {X Z : Observable}

theorem pinning (h : Pinning β n C) (hβ : 0 ≤ β) (hC : 0 < C)
    (hn : 0 < n) (hx : DependsOn X (box n : Set Site))
    (hz : ∀ᶠ k : ℕ in atTop, DependsOn Z (box k \ box (8*n) : Finset Site) ∧
      (∫ σ, |Z σ| ∂(XY.freeLaw β (box k \ box (4*n))).toMeasure) ≤ D) :
    |Infrared.pairing (XY.freeState β) X Z| ≤ C * C *
      ((∫ σ, |X σ| ∂(XY.freeLaw β (box (4*n))).toMeasure) * D) := by
  let U : Observable := ⟨fun σ => |X σ| * |Z σ|,X.continuous.abs.mul Z.continuous.abs⟩
  have ht := ((ProbabilityMeasure.continuous_integral_continuousMap U).tendsto _).comp
    (XY.tendsto_freeLaw hβ eventually_subset_box)
  have he : |Infrared.pairing (XY.freeState β) X Z| ≤
      ∫ σ, U σ ∂(XY.freeState β).toMeasure := by
    unfold Infrared.pairing
    refine abs_integral_le_integral_abs.trans_eq ?_
    simp only [U,ContinuousMap.coe_mk,abs_mul]
  refine he.trans (le_of_tendsto ht ?_)
  filter_upwards [hz,eventually_ge_atTop (8*n)] with k hk hkn
  exact (h.product hβ hC hn hkn hx hk.1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk.2
      (integral_nonneg fun _ => abs_nonneg _)) (mul_self_nonneg C))

def widthAt (a : ℕ → Spacing) (j i : ℕ) :=
  ⌊(scaledMesh (beat j) (a i)).val⁻¹⌋₊

def region (a : ℕ → Spacing) (j i k : ℕ) :=
  box k \ box (4 * widthAt a (j+4) i)

def covered (a : ℕ → Spacing) (j i k : ℕ) :=
  box k \ box (widthAt a j i)

theorem width_gap (a : ℕ → Spacing) (j i : ℕ) :
    8 * widthAt a (j+4) i ≤ widthAt a j i := by
  have h : 16 * widthAt a (j+4) i ≤ widthAt a j i := Moving.gap (a i) j 0
  omega

theorem transfer (ha : Aligned L b a u) (ht : Expansion.Trial L G H r u w Δ p C M E n)
    (hC : 0 < C) (j : ℕ) :
    ∃ U > (0:ℝ), ∀ᶠ i in atTop, ∀ Z : Observable, ∀ D : ℝ, 0 ≤ D →
      (∀ᶠ k in atTop, DependsOn Z (covered a j i k : Set Site) ∧
        (∫ σ, |Z σ| ∂(XY.freeLaw (L i).β (region a j i k)).toMeasure) ≤ D) →
      |Infrared.pairing (L i).state (source L G H r w i) Z| ≤ U * D := by
  let V := Expansion.price p (j+4) + 1
  have hV : 0 < V := add_pos (Expansion.price_pos ..) one_pos
  refine ⟨C*C*V,by positivity,?_⟩
  filter_upwards [ht.ready,Magnify.small_radius ht.large ht.inner ht.small (j+4),
    ht.back (j+4) V (lt_add_one _)] with i hi hr hb Z D hD hz
  let t := ((2:ℝ)^(j+4))⁻¹ * u i
  have hr' : (L i).radius t = widthAt a (j+4) i := (ha.radius _ _).symm
  have hn : 0 < widthAt a (j+4) i := by
    rw [← hr']
    exact (L i).radius_pos (hr.1.trans hr.2)
  have hg := width_gap a j i
  have hy : ∀ᶠ k in atTop,
      DependsOn Z (box k \ box (8 * widthAt a (j+4) i) : Finset Site) ∧
      (∫ σ, |Z σ| ∂(XY.freeLaw (L i).β (region a j i k)).toMeasure) ≤ D :=
    hz.mono fun k hk => ⟨hk.1.mono (Finset.coe_subset.mpr <|
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset hg)),hk.2⟩
  have he : DependsOn Z ((Panel.inner (scaledMesh (beat (j+4)) ∘ a) i : Set Site)ᶜ) := by
    obtain ⟨k,hk,-⟩ := hz.exists
    refine hk.mono (fun y h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 ?_)
    exact Cut.box_subset ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans hg) h₂
  rw [← ha.read G H r w (j+4) i he,layer,one_mul]
  let F : Observable := w i • (L i).prediction G H (r i) t
  have hx : DependsOn F (box (widthAt a (j+4) i) : Set Site) := by
    rw [← hr']
    have hd := (L i).prediction_depends G ht.inside hi.mesh hr.1 hr.2
    exact fun _ _ he => congrArg (w i * ·) (hd fun y hy => he y (Finset.mem_sdiff.mp hy).1)
  refine (pinning (hi.pin _ hn) hi.nonneg hC hn hx hy).trans ?_
  have hv : (∫ σ, |F σ| ∂(XY.freeLaw (L i).β (box (4 * widthAt a (j+4) i))).toMeasure) ≤ V := by
    rw [← hr']
    simp only [F,ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (ht.positive i),
      integral_const_mul]
    exact hb.le
  rw [mul_assoc (C*C)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hD) (mul_self_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal
end
