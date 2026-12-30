module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Localized
import Mathlib.Tactic.Linarith

/-! A conserved germ gives a localized field on an increasing family of
regions. The charge of a local operator does not depend on the cut-off. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H}

/-- The smeared divergence vanishes between heat factors. -/
def Germ.Conserved (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)) : Prop :=
  ∀ φ a, 0 < a → (g.heated hR hT).op (gradient φ) a a = 0

/-- Inner and outer regions of every radius around the origin. Seen from a
distant point an inner region lies in a distant part of the plane at that time. -/
structure Regions (R : ℝ × ℂ → Motion H) (net : Set ℂ → VonNeumannAlgebra H) (Ω : H)
    (A B : ℝ → VonNeumannAlgebra H) : Prop where
  mono : ∀ {r s}, 0 < r → r ≤ s → A r ≤ A s
  apart : ∀ r, 0 < r → A r ≤ (B r).commutant
  inner : ∀ r, 0 < r → ∀ p : ℝ × ℂ, ∀ u ≥ r, 4*u ≤ ‖p.2‖ → |p.1| ≤ u/4 → ∀ X ∈ A r,
    ∃ D : Set ℂ, IsOpen D ∧ (∀ y ∈ D, u ≤ ‖y‖) ∧ (R (-p)).conjStarAlgEquiv X ∈ net D
  outer : ∀ r, 0 < r → ∀ p : ℝ × ℂ, |p.1| ≤ r/8 → ‖p.2‖ ≤ 5*r → ∀ X ∈ B r,
    ∃ D : Set ℂ, IsOpen D ∧ (∀ y ∈ D, r ≤ ‖y‖) ∧ (R (-p)).conjStarAlgEquiv X ∈ net D
  dense : Dense {v | ∃ r, 0 < r ∧ ∃ X ∈ smooth (time R) (A r), X Ω = v}
  outer_dense : ∀ r, 0 < r →
    Dense ((fun Y : H →L[ℂ] H => Y Ω) '' (smooth (time R) (B r) : Set (H →L[ℂ] H)))

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)) (hc : Clock (time R) heat)

omit [CompleteSpace H] in
private theorem smeared_split {K : Fin 3 → H →L[ℂ] H} {h h₁ h₂ h₃ : Fin 3 → Test}
    (hs : ∀ k p, (h k).toFun p = (h₁ k).toFun p + (h₂ k).toFun p + (h₃ k).toFun p) :
    smeared hR K h = smeared hR K h₁ + smeared hR K h₂ + smeared hR K h₃ := by
  ext v
  change ∫ p, slice R K h v p = (∫ p, slice R K h₁ v p) + (∫ p, slice R K h₂ v p) + ∫ p, slice R K h₃ v p
  rw [← integral_add (slice_integrable hR K h₁ v) (slice_integrable hR K h₂ v)]
  refine Eq.trans ?_ (integral_add (f := fun p => slice R K h₁ v p + slice R K h₂ v p)
    ((slice_integrable hR K h₁ v).add (slice_integrable hR K h₂ v)) (slice_integrable hR K h₃ v))
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [slice,hs,add_smul,Finset.sum_add_distrib]

/-- Two cut-offs differ by a field far from the smaller region. -/
theorem field_split (hd : g.Conserved hR hT) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    ∃ l : Fin 3 → Test, (∀ k p, (l k).toFun p ≠ 0 → ∃ u, r ≤ u ∧ 4*u ≤ ‖p.2‖ ∧ |p.1| ≤ u/8) ∧
      ∀ v : orbit (time R), (g.heated hR hT).field hc (window r hr) v =
        (g.heated hR hT).field hc (window s (hr.trans_le hrs)) v + (g.heated hR hT).field hc l v := by
  obtain ⟨φ,l,hs,hl⟩ := window_split hr hrs
  refine ⟨l,hl,fun v => (g.heated hR hT).field_eq hc _ v ?_⟩
  refine (((g.heated hR hT).field_tendsto hc (window s (hr.trans_le hrs)) v).add
    ((g.heated hR hT).field_tendsto hc l v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h := smeared_split hR (K := fun k => g.op k a a) hs
  have h₀ := hd φ a ha
  change smeared hR _ (gradient φ) = 0 at h₀
  change smeared hR _ _ v.val + smeared hR _ _ v.val = smeared hR _ (window r hr) v.val
  rw [h,h₀,zero_add]
  rfl

/-- The localized field of a conserved germ. -/
theorem Germ.localized (hg : g.Local net) (hr : g.Real) (hd : g.Conserved hR hT)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hU : Group (time R)) (hΩ : ∀ t, time R t Ω = Ω) (hO : Regions R net Ω A B) :
    Localized Ω (g.heated hR hT) hc (fun i : {r : ℝ // 0 < r} => A i.val) (fun i => B i.val)
      (fun i => window i.val i.property) where
  group := hU
  fixed := hΩ
  directed i j := by
    rcases le_total i.val j.val with h | h
    · exact ⟨j,hO.mono i.property h,le_rfl⟩
    · exact ⟨i,le_rfl,hO.mono j.property h⟩
  apart i := hO.apart i.val i.property
  dense := by
    refine hO.dense.mono ?_
    rintro _ ⟨r,h,X,hX,rfl⟩
    exact ⟨⟨r,h⟩,X,hX,rfl⟩
  outer_dense i := hO.outer_dense i.val i.property
  real i a ha v w := heated_real g hR hT hr _ a ha v w
  commute i Y hY v := by
    refine field_away g hR hT hc hg hr hsym i.property ?_ (fun _ hv => smooth_orbit hY hv)
      (fun _ hv => smooth_orbit (star_mem hY) hv) v
    intro k p hp
    obtain ⟨h₁,h₂⟩ := window_support i.property k p hp
    exact hO.outer i.val i.property p h₁ h₂ Y (hU.mem_of_smooth hY)
  same {i j X} hi hj := by
    have key {i j : {r : ℝ // 0 < r}} (hij : i.val ≤ j.val) (hi : X ∈ smooth (time R) (A i.val)) :
        (g.heated hR hT).field hc (window i.val i.property) ⟨X Ω,smooth_orbit hi (fixed_orbit hΩ)⟩ -
            X ((g.heated hR hT).field hc (window i.val i.property) ⟨Ω,fixed_orbit hΩ⟩) =
          (g.heated hR hT).field hc (window j.val j.property) ⟨X Ω,smooth_orbit hi (fixed_orbit hΩ)⟩ -
            X ((g.heated hR hT).field hc (window j.val j.property) ⟨Ω,fixed_orbit hΩ⟩) := by
      obtain ⟨l,hl,he⟩ := field_split g hR hT hc hd i.property hij
      have hcom := field_away g hR hT hc (h := l) (X := X) hg hr hsym
        i.property (fun k p hp => ?_) (fun _ hv => smooth_orbit hi hv)
        (fun _ hv => smooth_orbit (star_mem hi) hv) ⟨Ω,fixed_orbit hΩ⟩
      · rw [he,he,map_add,hcom]
        abel
      · obtain ⟨u,hu,h₁,h₂⟩ := hl k p hp
        obtain ⟨D,ho,hD,hm⟩ := hO.inner i.val i.property p u hu h₁
          (h₂.trans (by linarith [i.property])) X (hU.mem_of_smooth hi)
        exact ⟨D,ho,fun y hy => hu.trans (hD y hy),hm⟩
    rcases le_total i.val j.val with h | h
    · exact key h hi
    · exact (key h hj).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
