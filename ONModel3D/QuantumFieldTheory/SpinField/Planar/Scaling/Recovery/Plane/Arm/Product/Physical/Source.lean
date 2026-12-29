module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Compress
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Forecast

/-! The physical space and the functions of the conditional codes satisfy
the three inputs of the comparison in the ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le origin localNet Hilbert)
open Light.Recover (pullback pullback_inner)
open Hole (Reading)
open Collar (Reads Word Joint pairVector mem_reads)
open Diagonal (net)
open Intersection (closed applied ops common)
open Recovery.Plane.Embedding (j)
open scoped Topology InnerProductSpace

private theorem projection_commute {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {p : H →ₗᵢ[ℂ] E}
    {M : VonNeumannAlgebra H} {T : E →L[ℂ] E} (h : Reduces p M T) :
    Commute (p.toContinuousLinearMap.comp p.toContinuousLinearMap.adjoint) T := by
  refine ContinuousLinearMap.ext fun v => ?_
  change p (p.toContinuousLinearMap.adjoint (T v)) = T (p (p.toContinuousLinearMap.adjoint v))
  rw [h.act]
  apply congrArg p
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪p x, T v⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h.adj,
    ← ContinuousLinearMap.adjoint_inner_left (pullback p T), ← ContinuousLinearMap.star_eq_adjoint (pullback p T),
    ContinuousLinearMap.adjoint_inner_right]
  rfl

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

local notation "K" => Light.Ultra.Space V Light.Wave.Layer

/-- The physical space and the functions of the codes in the ultraproduct. -/
def bridge {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint ρ π G a U μ V hd) :
    Bridge I.q (Hilbert hν v₀ τ) K := ⟨P, I.ι⟩

/-- Arbitrary bounded functions of the digits outside both holes. -/
def exteriors (F : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) :
    Set (Light.Ultra.Space F Light.Wave.Layer →L[ℂ] Light.Ultra.Space F Light.Wave.Layer) :=
  {A | ∃ (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1), Law.Outside F a (X ∪ Y) f ∧ Law.op F f hf = A}

include r hS ha hl hn he in
theorem side_commute {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint ρ π G a U μ V hd)
    (hoX : IsOpen X) (hneX : X.Nonempty) (hoY : IsOpen Y) (hneY : Y.Nonempty)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y) (i : Fin 2) (s : Set (Code × Code))
    (hs : MeasurableSet s) : Commute (bridge hν hu hW ht I).shadow (I.q.side i s hs) := by
  let A := (P).toContinuousLinearMap.comp (P).toContinuousLinearMap.adjoint
  have hA (w : Word ρ π G a U I.codes) : Commute A (Magnetic.op V w.b) ∧ Commute A (Magnetic.op V w.c) :=
    ⟨projection_commute (Diagonal.exterior r hν hS ha hl hn hu hW ht he hoY hneY w.reads_b.1 w.reads_b.2.1
        w.reads_b.2.2.1 w.reads_b.2.2.2),
      projection_commute (Diagonal.exterior r hν hS ha hl hn hu hW ht he hoX hneX w.reads_c.1 w.reads_c.2.1
        w.reads_c.2.2.1 w.reads_c.2.2.2)⟩
  have h := I.compress_cut (Collar.exists_word r hν hS ha hl hn hu hrX hrY I.codes) hA _
    ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hs)
  have he : (bridge hν hu hW ht I).shadow = I.compress A := by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    rw [Bridge.shadow_inner, I.compress_inner]
    change ⟪(P).toContinuousLinearMap.adjoint (I.ι y), (P).toContinuousLinearMap.adjoint (I.ι x)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [he]
  exact h

include r hS ha hl hn he in
theorem source {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint ρ π G a U μ V hd)
    (hoX : IsOpen X) (hneX : X.Nonempty) (hbX : Bornology.IsBounded X) (hoY : IsOpen Y)
    (hneY : Y.Nonempty) (hbY : Bornology.IsBounded Y) (hXY : Disjoint (closure X) (closure Y))
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y) (hrXY : Regular ρ ν μ π G a (X ∪ Y)) :
    (bridge hν hu hW ht I).Source (exteriors V a X Y) where
  side := side_commute r hν hS ha hl hn hu hW ht he I hoX hneX hoY hneY hrX hrY
  span := by
    rintro _ ⟨x, rfl⟩
    have hvac := Collar.vacuum_mem r hν hS ha hl hn hu hW ht he hoX hbX hXY hd (.inl (hbX.union hbY)) hrX hrXY
    have hx := Intersection.physical hν hW τ he hd hoX hbX hoY hbY
      (Physical.cyclic hν hS ha hl hn hu hW ht he X hoX hneX)
      (Physical.cyclic hν hS ha hl hn hu hW ht he Y hoY hneY) hvac x
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) hx
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, _, ⟨f, hf, ho, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨φ, hb'⟩ := mem_reads hb
    obtain ⟨ψ, hc'⟩ := mem_reads hc
    obtain ⟨w, rfl, rfl⟩ := exists_first r hu I.codes hrY hb' hrX hc'
    refine ⟨Law.op V f hf, ⟨f, hf, ho, rfl⟩, w.value _ (measurableSet_lt measurable_const I.measurable_k), ?_⟩
    change Law.op V f hf (I.ι _) = _
    rw [I.read, pairVector]
    have h₁ (b : ℕ → Reading) (x) : Law.op V f hf (Magnetic.op V b x) = Magnetic.op V b (Law.op V f hf x) :=
      congrArg (fun T => T x) (Law.op_read V f hf b).eq
    have h₂ (b c : ℕ → Reading) (x) : Magnetic.op V b (Magnetic.op V c x) = Magnetic.op V c (Magnetic.op V b x) :=
      congrArg (fun T => T x) (Diagonal.op_commute V b c).eq
    rw [h₁, h₁, h₂]
  exterior := by
    rintro _ ⟨f, hf, ho, rfl⟩ x ⟨ζ, hζ⟩
    have hoX' : Law.Outside V a X f := ho.mono fun p hp x y hxy => hp x y
      (Reset.rest_mono p (fun k hk => by
        rw [Law.mem_bits] at hk ⊢
        exact ⟨hk.1, .inl hk.2⟩) hxy)
    obtain ⟨c, hc, hcomp, hred⟩ := Diagonal.compress r hν hS ha hl hn hu hW ht he hoX hneX hbX hrX f hf hoX'
    obtain ⟨ψ, hc'⟩ := mem_reads hc
    obtain ⟨w, hwb, rfl⟩ := exists_first r hu I.codes hrY (one_reads Y) hrX hc'
    refine ⟨I.multiply w x, fun ξ => ?_⟩
    change ⟪Law.op V f hf (I.ι x), P ξ⟫_ℂ = ⟪I.ι (I.multiply w x), P ξ⟫_ℂ
    change P ζ = I.ι x at hζ
    rw [I.ι_multiply, hwb, op_one, one_apply_eq_self, ← hζ, ← inner_conj_symm, ← pullback_inner, hcomp,
      pullback_inner, inner_conj_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical
end
