module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Density.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Record

/-! The true vacuum is the image of a nonnegative function of the codes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J_le)
open Hole (Reading)
open Product (Code)
open NonGaussian (betaChi)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}

/-- A nonnegative limit of readings off a window is a nonnegative function of the slot. -/
theorem slot_function (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2)
    (hD : Regular ρ ν μ π G a (omitted X Y i)) {b : ℕ → Reading} {f : Field 2 → ℝ}
    (hb : Reads ρ π G a U (omitted X Y i) b f) (h₀ : ∀ φ, 0 ≤ f φ) :
    ∃ F : Code × Code → ℝ, Measurable F ∧ (∀ z, |F z| ≤ 1) ∧ (∀ z, 0 ≤ F z) ∧
      f =ᵐ[μ.toMeasure] fun φ => F (C.slot i φ) := by
  have hf : MemLp f 2 μ.toMeasure :=
    MemLp.of_bound (hb.2.1.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb.2.2.1 φ))
  obtain ⟨g,hg,hfg⟩ := Action.strong_record r hu hD hf b hb.1 hb.2.2.2
  have hgb : ∀ᵐ φ ∂μ.toMeasure, |g φ| ≤ 1 := by
    filter_upwards [hfg] with φ hφ
    rw [← hφ]
    exact hb.2.2.1 φ
  obtain ⟨F,hF,hFb,hgF⟩ := (C.generates_x i).bounded (J_le μ _) hg.measurable zero_le_one hgb
  refine ⟨fun z => |F z.2|,(hF.comp measurable_snd).abs,fun z => ?_,fun _ => abs_nonneg _,?_⟩
  · rw [abs_abs]
    exact hFb _
  · filter_upwards [hfg,hgF] with φ h₁ h₂
    change f φ = |F (C.x i φ)|
    rw [show F (C.x i φ) = g φ from h₂.symm,← h₁,abs_of_nonneg (h₀ φ)]

theorem exists_root
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y) (hrZ : Regular ρ ν μ π G a (X ∪ Y))
    (C : Codes μ X Y) (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s)
    (ι : (C.chart s hs).space →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer)
    (hι : ∀ w : Word ρ π G a U C, ι (w.value s hs) = pairVector V a X Y hd w.b w.c) :
    ∃ x ∈ positive (C.chart s hs).law, ι x = Light.Ultra.vector V Light.Wave.state := by
  have hcl : IsClosed (ι '' positive (C.chart s hs).law) :=
    ι.isometry.isClosedEmbedding.isClosedMap _ positive_closed
  have hmem : Light.Ultra.vector V Light.Wave.state ∈ closure (ι '' positive (C.chart s hs).law) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨I,_,u,v,f,g,c,hc,hf,hg,h⟩ := approximate r hν hS ha hl hn hu ht he hi hv hoX hbX hXY hd hZ
      hrX hrZ (half_pos hε)
    have hword (j : I) : ∃ w : Word ρ π G a U C, w.b = u j ∧ w.c = v j ∧
        w.value s hs ∈ positive (C.chart s hs).law := by
      obtain ⟨F,hF,bF,pF,eF⟩ := slot_function r hu C 0 hrY (hf j).1 (hf j).2
      obtain ⟨H,hH,bH,pH,eH⟩ := slot_function r hu C 1 hrX (hg j).1 (hg j).2
      refine ⟨⟨u j,v j,F,H,hF,hH,bF,bH,f j,g j,(hf j).1,(hg j).1,eF,eH⟩,rfl,rfl,?_⟩
      filter_upwards [(pairFun_memLp (C.chart s hs).law hF hH bF bH).coeFn_toLp] with z hz
      change 0 ≤ (((pairFun_memLp (C.chart s hs).law hF hH bF bH).toLp _) z).re ∧
        (((pairFun_memLp (C.chart s hs).law hF hH bF bH).toLp _) z).im = 0
      rw [hz,pairFun,Complex.ofReal_re,Complex.ofReal_im]
      exact ⟨mul_nonneg (pF _) (pH _),rfl⟩
    choose w hwb hwc hw using hword
    refine ⟨_,⟨(c : ℂ) • ∑ j, (w j).value s hs,positive_smul hc (positive_sum _ hw),?_⟩,
      (dist_eq_norm _ _).trans_lt (h.trans_lt (half_lt_self hε))⟩
    rw [vector_approximant,map_smul,map_sum]
    simp only [hι,hwb,hwc,pairVector]
  rw [hcl.closure_eq] at hmem
  exact hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
