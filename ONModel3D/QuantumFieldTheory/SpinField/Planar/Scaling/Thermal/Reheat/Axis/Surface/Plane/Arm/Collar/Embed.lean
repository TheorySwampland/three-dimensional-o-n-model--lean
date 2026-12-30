module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Embed.Word
import Mathlib.Tactic.Ring

/-! Products of conditional readings form a total family and realize
the two-record function space by a common isometric embedding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory
open Equator.Loop.Time
open Equator.Loop.Time.Light (Index mesh)
open Equator.Contact.Outer.Multiply
open Recovery.Plane.Arm.Product (Code)
open Recovery.Plane.Arm.Collar.Word (value)
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)
open scoped Topology InnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ) (hsc : Opening.Buffer.Screens)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U) {X Y : Set ℂ} (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y) (hrZ : Opening.Regular ρ β μ π G a (X ∪ Y))
    (C : Codes μ X Y) (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s)

include r hS h hsc hu hv hZ hrZ in
theorem same_gram : SameGram (fun w : Word ρ π G a U C => w.value s hs)
    (fun w => pairVector β V a X Y hd w.b w.c) := by
  intro v w
  rw [pairVector_inner r hS h hsc hu hv hd hZ hrZ v.reads_b v.reads_c w.reads_b w.reads_c]
  have h₁ : μ.toMeasure[fun φ => v.f φ * w.f φ | Recovery.Plane.Footprint.J μ (closure (X ∪ Y))ᶜ] =ᵐ[μ.toMeasure]
      μ.toMeasure[fun φ => (product v r.mesh r.field w).F (C.slot 0 φ) | Recovery.Plane.Footprint.J μ (closure (X ∪ Y))ᶜ] :=
    condExp_congr_ae (v.f_eq.mul w.f_eq)
  have h₂ : μ.toMeasure[fun φ => v.g φ * w.g φ | Recovery.Plane.Footprint.J μ (closure (X ∪ Y))ᶜ] =ᵐ[μ.toMeasure]
      μ.toMeasure[fun φ => (product v r.mesh r.field w).H (C.slot 1 φ) | Recovery.Plane.Footprint.J μ (closure (X ∪ Y))ᶜ] :=
    condExp_congr_ae (v.g_eq.mul w.g_eq)
  let u := product v r.mesh r.field w
  refine (congrArg Complex.ofReal ((integral_congr_ae (h₁.mul h₂)).trans
    (C.integral_pair s hs u.measurable_F u.F_le u.measurable_H u.H_le).symm)).trans ?_
  rw [L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(pairFun_memLp (C.chart s hs).law v.measurable_F v.measurable_H v.F_le v.H_le).coeFn_toLp,
    (pairFun_memLp (C.chart s hs).law w.measurable_F w.measurable_H w.F_le w.H_le).coeFn_toLp] with z hz hz'
  change _ = ⟪v.value s hs z,w.value s hs z⟫_ℂ
  rw [Recovery.Plane.Arm.Collar.Word.value,Recovery.Plane.Arm.Collar.Word.value,hz,hz',RCLike.inner_apply',pairFun,pairFun,Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  change v.F _ * w.F _ * (v.H _ * w.H _) = v.F _ * v.H _ * (w.F _ * w.H _)
  ring

omit [IsProbabilityMeasure ρ] in
include r hS h hu hrX hrY in
theorem exists_word {F H : Code × Code → ℝ} (hF : Measurable F) (hH : Measurable H)
    (bF : ∀ z, |F z| ≤ 1) (bH : ∀ z, |H z| ≤ 1) : ∃ w : Word ρ π G a U C, w.F = F ∧ w.H = H := by
  obtain ⟨b,f,hb,hf⟩ := exists_reads r hS h hu hrY (hF.comp (C.measurable_slot 0)) (fun _ => bF _)
  obtain ⟨c,g,hc,hg⟩ := exists_reads r hS h hu hrX (hH.comp (C.measurable_slot 1)) (fun _ => bH _)
  exact ⟨⟨b,c,F,H,hF,hH,bF,bH,f,g,hb,hc,hf,hg⟩,rfl,rfl⟩

omit [IsProbabilityMeasure ρ] in
include r hS h hu hrX hrY in
theorem words_total : Total (fun w : Word ρ π G a U C => w.value s hs) := by
  refine dense_of_marks (C.chart s hs).law _ fun A B hA hB => ?_
  obtain ⟨w,hF,hH⟩ := exists_word r hS h hu hrX hrY C (measurable_mark hA)
    (measurable_mark hB) (mark_le A) (mark_le B)
  refine Submodule.subset_span ⟨w,?_⟩
  simp only [Recovery.Plane.Arm.Collar.Word.value,hF,hH]

include r hS h hsc hu hv hZ hrX hrY hrZ in
/-- The embedding sends a product function to its two readings applied to
the root, and turns multiplication by such a function into these readings. -/
theorem exists_embedding :
    ∃ ι : (C.chart s hs).space →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer,
      ∀ w : Word ρ π G a U C, ι (w.value s hs) = pairVector β V a X Y hd w.b w.c ∧
        ∀ x, ι (w.act s hs x) = Magnetic.op V w.b (Magnetic.op V w.c (ι x)) := by
  have hgram := same_gram r hS h hsc hu hv hd hZ hrZ C s hs
  have htotal := words_total r hS h hu hrX hrY C s hs
  let ι := hgram.isometry htotal
  have hι (w : Word ρ π G a U C) : ι (w.value s hs) = pairVector β V a X Y hd w.b w.c :=
    hgram.isometry_apply htotal w
  refine ⟨ι,fun w => ⟨hι w,fun x => ?_⟩⟩
  let L := ι.toContinuousLinearMap.comp (w.act s hs)
  let R := (Magnetic.op V w.b).comp ((Magnetic.op V w.c).comp ι.toContinuousLinearMap)
  have h : L = R := by
    refine ContinuousLinearMap.ext_on htotal ?_
    rintro _ ⟨v,rfl⟩
    have hval : w.act s hs (v.value s hs) = (product w r.mesh r.field v).value s hs := by
      apply Lp.ext
      let u := product w r.mesh r.field v
      filter_upwards [w.act_ae s hs (v.value s hs),
        (pairFun_memLp (C.chart s hs).law v.measurable_F v.measurable_H v.F_le v.H_le).coeFn_toLp,
        (pairFun_memLp (C.chart s hs).law u.measurable_F u.measurable_H u.F_le u.H_le).coeFn_toLp]
        with z h₁ h₂ h₃
      rw [h₁]
      change _ * v.value s hs z = u.value s hs z
      rw [Recovery.Plane.Arm.Collar.Word.value,Recovery.Plane.Arm.Collar.Word.value,h₂,h₃,pairFun,pairFun,pairFun,← Complex.ofReal_mul]
      congr 1
      change w.F _ * w.H _ * (v.F _ * v.H _) = w.F _ * v.F _ * (w.H _ * v.H _)
      ring
    change ι (w.act s hs (v.value s hs)) = Magnetic.op V w.b (Magnetic.op V w.c (ι (v.value s hs)))
    rw [hval,hι,hι,pairVector_mul]
    rfl
  exact congrArg (fun T => T x) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
