module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Separated support after inversion is uniform in both mesh and time.
The fixed physical windows are first inverted, then multiplied by
the clock scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical MeasureTheory Filter
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

open Stress.Geometry (radius_smul)

private theorem uniform {K : Fin m → Set (Point 2)} (hc : ∀ k, IsCompact (K k))
    (hd : Pairwise fun k l => Disjoint (K k) (K l)) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ (∀ k, ∀ x ∈ K k, radius x ≤ L) ∧
      ∀ k l, k ≠ l → ∀ x ∈ K k, ∀ y ∈ K l, δ ≤ radius (x-y) := by
  have hu : ∀ᶠ L : ℝ in atTop, ∀ k, ∀ x ∈ K k, radius x ≤ L := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨B,hB⟩ := ((hc k).image Collision.radius_continuous).bddAbove
    filter_upwards [eventually_ge_atTop B] with L hL x hx
    exact (hB ⟨x,hx,rfl⟩).trans hL
  have hl : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k l, k ≠ l →
      ∀ x ∈ K k, ∀ y ∈ K l, δ ≤ radius (x-y) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
    by_cases hkl : k = l
    · exact .of_forall fun _ h => (h hkl).elim
    by_cases he : (K k ×ˢ K l).Nonempty
    · let F := fun p : Point 2 × Point 2 => radius (p.1-p.2)
      have hF : Continuous F := Collision.radius_continuous.comp
        (continuous_fst.sub continuous_snd)
      obtain ⟨p,hp,hmin⟩ := ((hc k).prod (hc l)).exists_isMinOn he hF.continuousOn
      have hn : p.1 ≠ p.2 := fun eq => Set.disjoint_left.mp (hd hkl) hp.1 (eq.symm ▸ hp.2)
      have h₀ : 0 < F p := Collision.radius_pos (sub_ne_zero.mpr hn)
      filter_upwards [(eventually_lt_nhds h₀).filter_mono nhdsWithin_le_nhds]
        with δ hδ _ x hx y hy
      exact hδ.le.trans (hmin (show (x,y) ∈ K k ×ˢ K l from ⟨hx,hy⟩))
    exact .of_forall fun _ _ x hx y hy => (he ⟨(x,y),hx,hy⟩).elim
  obtain ⟨L,hL,hu⟩ := ((eventually_gt_atTop 0).and hu).exists
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hl⟩ := (hp.and hl).exists
  exact ⟨δ,L,hδ,hL,hu,hl⟩

theorem geometry (hg : Valid g) (Δ : ℝ) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (z : Spacing → Spacing) (a s : Spacing),
      (∀ k x, price z a (image Δ s g) k x ≠ 0 → radius (Stress.position a x) ≤ L*s.val) ∧
      ∀ k l, k ≠ l → ∀ x y, price z a (image Δ s g) k x ≠ 0 →
        price z a (image Δ s g) l y ≠ 0 →
        δ*s.val ≤ radius (Stress.position a x - Stress.position a y) := by
  have hgood (k : Fin m) : UniqueCFT.Kelvin.Good (g k) := (entry (fun _ => 0) hg).property.1 k
  let G k := placeTest Δ quarter 0 (kelvin Δ (g k))
  have hc (k) : HasCompactSupport ⇑(G k) :=
    placeTest_compact _ _ _ ((kelvin_acts Δ).good (hgood k)).1
  have hd : Pairwise fun k l => Disjoint (tsupport ⇑(G k)) (tsupport ⇑(G l)) := by
    intro k l hkl
    have hi : Function.Injective (fun y : Point 2 => quarter.val • y + 0) := by
      intro x y hxy
      exact smul_right_injective _ quarter.property.ne' (add_right_cancel hxy)
    have hu := (Set.disjoint_image_of_injective UniqueCFT.Kelvin.inv_bijective.1
      (hg.disjoint hkl)).mono ((kelvin_acts Δ).support (hgood k))
        ((kelvin_acts Δ).support (hgood l))
    exact (Set.disjoint_image_of_injective hi hu).mono
      (placeTest_support _ _ _ ((kelvin_acts Δ).good (hgood k)).1)
      (placeTest_support _ _ _ ((kelvin_acts Δ).good (hgood l)).1)
  obtain ⟨δ,L,hδ,hL,hu,hl⟩ := uniform (K := fun k => tsupport ⇑(G k)) hc hd
  refine ⟨δ,L,hδ,hL,fun z a s => ?_⟩
  have hw (k x) (hx : price z a (image Δ s g) k x ≠ 0) :
      ∃ y ∈ tsupport ⇑(G k), s.val • y = Stress.position a x := by
    rw [price,samplePoint_inverseMesh] at hx
    obtain ⟨y,hy,he⟩ := placeTest_support Δ s 0 (hc k)
      (subset_tsupport _ (Function.mem_support.mpr (mul_ne_zero_iff.mp hx).2))
    exact ⟨y,hy,(add_zero _).symm.trans he⟩
  constructor
  · intro k x hx
    obtain ⟨y,hy,he⟩ := hw k x hx
    rw [← he,radius_smul s.property.le,mul_comm L]
    exact mul_le_mul_of_nonneg_left (hu k y hy) s.property.le
  intro k l hkl x y hx hy
  obtain ⟨v,hv,he⟩ := hw k x hx
  obtain ⟨w,hw,he'⟩ := hw l y hy
  rw [← he,← he',← smul_sub,radius_smul s.property.le,mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hl k l hkl v hv w hw) s.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
