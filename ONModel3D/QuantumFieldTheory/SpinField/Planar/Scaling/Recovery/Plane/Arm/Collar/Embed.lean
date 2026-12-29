module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed.Codes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal
import Mathlib.Tactic.Ring

/-! Square-integrable functions of the two conditional records embed in the
physical ultraproduct by their readings applied to the conditional root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Law (root)
open Product (Code)
open NonGaussian (betaChi)
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)
open scoped Topology InnerProductSpace

/-- A reading of each side whose limits are given functions of the codes. -/
structure Word {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (π : ℕ → Ξ → SpinConfiguration 2)
    (G : Ξ → Field 2) (a : ℕ → Spacing) (U : Ultrafilter ℕ) {μ : FieldLaw 2} {X Y : Set ℂ}
    (C : Codes μ X Y) where
  b : ℕ → Reading
  c : ℕ → Reading
  F : Code × Code → ℝ
  H : Code × Code → ℝ
  measurable_F : Measurable F
  measurable_H : Measurable H
  F_le : ∀ z, |F z| ≤ 1
  H_le : ∀ z, |H z| ≤ 1
  f : Field 2 → ℝ
  g : Field 2 → ℝ
  reads_b : Reads ρ π G a U Y b f
  reads_c : Reads ρ π G a U X c g
  f_eq : f =ᵐ[μ.toMeasure] fun φ => F (C.slot 0 φ)
  g_eq : g =ᵐ[μ.toMeasure] fun φ => H (C.slot 1 φ)

namespace Word

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {X Y : Set ℂ}
    {C : Codes μ X Y} (w : Word ρ π G a U C) (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s)

/-- The function of the two slots. -/
def value : (C.chart s hs).space :=
  (pairFun_memLp _ w.measurable_F w.measurable_H w.F_le w.H_le).toLp _

theorem measurable_fun : Measurable (pairFun w.F w.H) :=
  Complex.measurable_ofReal.comp ((w.measurable_F.comp (measurable_slot 0)).mul
    (w.measurable_H.comp (measurable_slot 1)))

theorem fun_le (z : Code × (Fin 2 → Code)) : ‖pairFun w.F w.H z‖ ≤ 1 := by
  rw [pairFun,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (w.H_le _)).trans (w.F_le _)

/-- Multiplication by the function of the two slots. -/
def act : (C.chart s hs).space →L[ℂ] (C.chart s hs).space :=
  Product.multiplier (C.chart s hs).law (pairFun w.F w.H) w.measurable_fun ⟨1,w.fun_le⟩

theorem act_ae (x : (C.chart s hs).space) :
    ⇑(w.act s hs x) =ᵐ[(C.chart s hs).law] fun z => pairFun w.F w.H z * x z :=
  Product.multiplier_ae _ _ _ _ _

/-- The product of two words, side by side. -/
def mul [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
    (v : Word ρ π G a U C) : Word ρ π G a U C where
  b i := Magnetic.multiply (w.b i) (v.b i)
  c i := Magnetic.multiply (w.c i) (v.c i)
  F z := w.F z * v.F z
  H z := w.H z * v.H z
  measurable_F := w.measurable_F.mul v.measurable_F
  measurable_H := w.measurable_H.mul v.measurable_H
  F_le z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (v.F_le _)).trans (w.F_le _)
  H_le z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (v.H_le _)).trans (w.H_le _)
  f φ := w.f φ * v.f φ
  g φ := w.g φ * v.g φ
  reads_b := w.reads_b.multiply hπ hG v.reads_b
  reads_c := w.reads_c.multiply hπ hG v.reads_c
  f_eq := w.f_eq.mul v.f_eq
  g_eq := w.g_eq.mul v.g_eq

end Word

theorem pairVector_mul (V : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)
    (b c b' c' : ℕ → Reading) :
    Magnetic.op V b (Magnetic.op V c (pairVector V a X Y hd b' c')) =
      pairVector V a X Y hd (fun i => Magnetic.multiply (b i) (b' i))
        (fun i => Magnetic.multiply (c i) (c' i)) := by
  have h := congrArg (fun T => T (Magnetic.op V c' (Light.Ultra.vector V (root a X Y hd))))
    (Diagonal.op_commute V c b').eq
  simp only [pairVector,Magnetic.op_multiply,mul_apply_eq_comp] at h ⊢
  rw [h]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U) {X Y : Set ℂ} (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y) (hrZ : Regular ρ ν μ π G a (X ∪ Y))
    (C : Codes μ X Y) (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s)

include r hν hS ha hl hn hu hv hZ hrZ in
theorem same_gram : SameGram (fun w : Word ρ π G a U C => w.value s hs)
    (fun w => pairVector V a X Y hd w.b w.c) := by
  intro v w
  rw [pairVector_inner r hν hS ha hl hn hu hv hd hZ hrZ v.reads_b v.reads_c w.reads_b w.reads_c]
  have h₁ : μ.toMeasure[fun φ => v.f φ * w.f φ | Footprint.J μ (closure (X ∪ Y))ᶜ] =ᵐ[μ.toMeasure]
      μ.toMeasure[fun φ => (v.mul r.mesh r.field w).F (C.slot 0 φ) | Footprint.J μ (closure (X ∪ Y))ᶜ] :=
    condExp_congr_ae (v.f_eq.mul w.f_eq)
  have h₂ : μ.toMeasure[fun φ => v.g φ * w.g φ | Footprint.J μ (closure (X ∪ Y))ᶜ] =ᵐ[μ.toMeasure]
      μ.toMeasure[fun φ => (v.mul r.mesh r.field w).H (C.slot 1 φ) | Footprint.J μ (closure (X ∪ Y))ᶜ] :=
    condExp_congr_ae (v.g_eq.mul w.g_eq)
  let u := v.mul r.mesh r.field w
  refine (congrArg Complex.ofReal ((integral_congr_ae (h₁.mul h₂)).trans
    (C.integral_pair s hs u.measurable_F u.F_le u.measurable_H u.H_le).symm)).trans ?_
  rw [L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(pairFun_memLp (C.chart s hs).law v.measurable_F v.measurable_H v.F_le v.H_le).coeFn_toLp,
    (pairFun_memLp (C.chart s hs).law w.measurable_F w.measurable_H w.F_le w.H_le).coeFn_toLp] with z hz hz'
  change _ = ⟪v.value s hs z,w.value s hs z⟫_ℂ
  rw [Word.value,Word.value,hz,hz',RCLike.inner_apply',pairFun,pairFun,Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  change v.F _ * w.F _ * (v.H _ * w.H _) = v.F _ * v.H _ * (w.F _ * w.H _)
  ring

omit [IsProbabilityMeasure ρ] in
include r hν hS ha hl hn hu hrX hrY in
theorem exists_word {F H : Code × Code → ℝ} (hF : Measurable F) (hH : Measurable H)
    (bF : ∀ z, |F z| ≤ 1) (bH : ∀ z, |H z| ≤ 1) : ∃ w : Word ρ π G a U C, w.F = F ∧ w.H = H := by
  obtain ⟨b,f,hb,hf⟩ := exists_reads r hν hS ha hl hn hu hrY (hF.comp (C.measurable_slot 0)) (fun _ => bF _)
  obtain ⟨c,g,hc,hg⟩ := exists_reads r hν hS ha hl hn hu hrX (hH.comp (C.measurable_slot 1)) (fun _ => bH _)
  exact ⟨⟨b,c,F,H,hF,hH,bF,bH,f,g,hb,hc,hf,hg⟩,rfl,rfl⟩

omit [IsProbabilityMeasure ρ] in
include r hν hS ha hl hn hu hrX hrY in
theorem words_total : Total (fun w : Word ρ π G a U C => w.value s hs) := by
  refine dense_of_marks (C.chart s hs).law _ fun A B hA hB => ?_
  obtain ⟨w,hF,hH⟩ := exists_word r hν hS ha hl hn hu hrX hrY C (measurable_mark hA)
    (measurable_mark hB) (mark_le A) (mark_le B)
  refine Submodule.subset_span ⟨w,?_⟩
  simp only [Word.value,hF,hH]

include r hν hS ha hl hn hu hv hZ hrX hrY hrZ in
/-- The embedding sends a product function to its two readings applied to
the root, and turns multiplication by such a function into these readings. -/
theorem exists_embedding :
    ∃ ι : (C.chart s hs).space →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer,
      ∀ w : Word ρ π G a U C, ι (w.value s hs) = pairVector V a X Y hd w.b w.c ∧
        ∀ x, ι (w.act s hs x) = Magnetic.op V w.b (Magnetic.op V w.c (ι x)) := by
  have hgram := same_gram r hν hS ha hl hn hu hv hd hZ hrZ C s hs
  have htotal := words_total r hν hS ha hl hn hu hrX hrY C s hs
  let ι := hgram.isometry htotal
  have hι (w : Word ρ π G a U C) : ι (w.value s hs) = pairVector V a X Y hd w.b w.c :=
    hgram.isometry_apply htotal w
  refine ⟨ι,fun w => ⟨hι w,fun x => ?_⟩⟩
  let L := ι.toContinuousLinearMap.comp (w.act s hs)
  let R := (Magnetic.op V w.b).comp ((Magnetic.op V w.c).comp ι.toContinuousLinearMap)
  have h : L = R := by
    refine ContinuousLinearMap.ext_on htotal ?_
    rintro _ ⟨v,rfl⟩
    have hval : w.act s hs (v.value s hs) = (w.mul r.mesh r.field v).value s hs := by
      apply Lp.ext
      let u := w.mul r.mesh r.field v
      filter_upwards [w.act_ae s hs (v.value s hs),
        (pairFun_memLp (C.chart s hs).law v.measurable_F v.measurable_H v.F_le v.H_le).coeFn_toLp,
        (pairFun_memLp (C.chart s hs).law u.measurable_F u.measurable_H u.F_le u.H_le).coeFn_toLp]
        with z h₁ h₂ h₃
      rw [h₁]
      change _ * v.value s hs z = u.value s hs z
      rw [Word.value,Word.value,h₂,h₃,pairFun,pairFun,pairFun,← Complex.ofReal_mul]
      congr 1
      change w.F _ * w.H _ * (v.F _ * v.H _) = w.F _ * v.F _ * (w.H _ * v.H _)
      ring
    change ι (w.act s hs (v.value s hs)) = Magnetic.op V w.b (Magnetic.op V w.c (ι (v.value s hs)))
    rw [hval,hι,hι,pairVector_mul]
    rfl
  exact congrArg (fun T => T x) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
