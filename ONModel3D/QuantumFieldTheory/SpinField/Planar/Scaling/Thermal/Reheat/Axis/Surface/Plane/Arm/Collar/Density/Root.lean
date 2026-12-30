module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Density.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical.Code

/-! Nonnegative exterior readings approximate the thermal vacuum by
nonnegative functions of the two conditional records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory
open Equator.Loop.Time
open Light (Index mesh)
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Arm.Product (Code)
open Planar.Recovery.Plane.Arm.Collar (positive_closed positive_smul positive_sum)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))

include r in
theorem slot_function
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2)
    (hD : Opening.Regular ρ β μ π G a (omitted X Y i)) {b : ℕ → Reading} {f : Field 2 → ℝ}
    (hb : Reads ρ π G a U (omitted X Y i) b f) (h₀ : ∀ φ, 0 ≤ f φ) :
    ∃ F : Code × Code → ℝ, Measurable F ∧ (∀ z, |F z| ≤ 1) ∧ (∀ z, 0 ≤ F z) ∧
      f =ᵐ[μ.toMeasure] fun φ => F (C.slot i φ) := by
  obtain ⟨F,hF,hFb,hgF⟩ := Product.Physical.code_reads r hu C i hD hb
  refine ⟨fun z => |F z.2|,(hF.comp measurable_snd).abs,fun z => ?_,fun _ => abs_nonneg _,?_⟩
  · rw [abs_abs]
    exact hFb _
  · filter_upwards [hgF] with φ hφ
    change f φ = |F (C.x i φ)|
    rw [← show f φ = F (C.x i φ) from hφ,abs_of_nonneg (h₀ φ)]

include r in
theorem exists_root
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Opening.Expands r)
    (hcorner : Guard.Corner) (hscr : Opening.Buffer.Screens)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y) (hrZ : Opening.Regular ρ β μ π G a (X ∪ Y))
    (C : Codes μ X Y) (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s)
    (ι : (C.chart s hs).space →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer)
    (hι : ∀ w : Word ρ π G a U C, ι (w.value s hs) = pairVector β V a X Y hd w.b w.c) :
    ∃ x ∈ Planar.Recovery.Plane.Arm.Collar.positive (C.chart s hs).law, ι x = Light.Ultra.vector V (Surface.state β) := by
  have hcl : IsClosed (ι '' Planar.Recovery.Plane.Arm.Collar.positive (C.chart s hs).law) :=
    ι.isometry.isClosedEmbedding.isClosedMap _ positive_closed
  have hmem : Light.Ultra.vector V (Surface.state β) ∈ closure (ι '' Planar.Recovery.Plane.Arm.Collar.positive (C.chart s hs).law) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨I,_,u,v,f,g,c,hc,hf,hg,h⟩ := approximate r hS hβ hu ht he hi hcorner hscr hv hoX hbX hXY hd hZ
      hrX hrZ (half_pos hε)
    have hword (j : I) : ∃ w : Word ρ π G a U C, w.b = u j ∧ w.c = v j ∧
        w.value s hs ∈ Planar.Recovery.Plane.Arm.Collar.positive (C.chart s hs).law := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
end
