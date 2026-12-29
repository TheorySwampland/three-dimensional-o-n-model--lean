module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Share
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code.Pair
import Mathlib.Tactic.Ring

/-! The weighted reset of either hole replaces the function of its own slot
by the shrink factor times a weighted conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical Scaling Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Collar (Reads Codes Word pairVector)
open scoped Topology

/-- The mean of a function of one slot given the common code. -/
def slotMean {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2) (F : Code × Code → ℝ) (c : Code) : ℝ :=
  ∫ b, F (c, b) ∂((C.chart Set.univ MeasurableSet.univ).slot i c)

theorem slotMean_measurable {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2)
    {F : Code × Code → ℝ} (hF : Measurable F) : Measurable (slotMean C i F) :=
  (hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := (C.chart Set.univ MeasurableSet.univ).slot i)).measurable

theorem slotMean_le {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2)
    {F : Code × Code → ℝ} (bF : ∀ z, |F z| ≤ 1) (c : Code) : |slotMean C i F c| ≤ 1 := by
  unfold slotMean
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (C.chart Set.univ MeasurableSet.univ).slot i c)
      (.of_forall fun b => (Real.norm_eq_abs _).trans_le (bF (c, b)))

private theorem slotMean_ae {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2)
    {F : Code × Code → ℝ} (hF : Measurable F) (bF : ∀ z, |F z| ≤ 1) :
    (fun φ => slotMean C i F (C.c φ)) =ᵐ[μ.toMeasure]
      μ.toMeasure[fun φ => F (C.slot i φ) | Footprint.J μ (closure (X ∪ Y))ᶜ] :=
  Record.mean_ae μ.toMeasure (Footprint.J_le μ _) C.measurable_c C.generates_c (C.ambient_x i) hF bF

/-- The new function of the slot of the hole. -/
def slotReset {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2) (R : Code → ℝ)
    (F : Code × Code → ℝ) (z : Code × Code) : ℝ :=
  R z.2 * slotMean C i (fun z => R z.2 * F z) z.1

variable {V : Ultrafilter Index}

theorem pair_symm (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y) (b c : ℕ → Reading) :
    pairVector V a X Y hd b c = pairVector V a Y X hd.symm c b := by
  have h : Law.root a X Y hd = Law.root a Y X hd.symm := Subtype.ext (funext fun p => by
    change Law.rootVector a X Y p = Law.rootVector a Y X p
    rw [Law.rootVector, Law.rootVector, Law.reference_symm])
  rw [pairVector, pairVector, h]
  exact congrArg (fun T => T (Ultra.vector V (Law.root a Y X hd.symm))) (Diagonal.op_commute V b c).eq

private theorem product_le {R : Code → ℝ} (hR : ∀ c, 0 < R c ∧ R c ≤ 1) {q : ℝ} (hq : |q| ≤ 1) (c : Code) :
    |R c * q| ≤ 1 := by
  rw [abs_mul, abs_of_pos (hR c).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hR c).2).trans hq

theorem slotReset_measurable {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2) {R : Code → ℝ}
    (hR : Measurable R) {F : Code × Code → ℝ} (hF : Measurable F) : Measurable (slotReset C i R F) :=
  (hR.comp measurable_snd).mul
    ((slotMean_measurable C i ((hR.comp measurable_snd).mul hF)).comp measurable_fst)

theorem slotReset_le {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2) {R : Code → ℝ}
    (hR : ∀ c, 0 < R c ∧ R c ≤ 1) {F : Code × Code → ℝ} (bF : ∀ z, |F z| ≤ 1) (z : Code × Code) :
    |slotReset C i R F z| ≤ 1 :=
  product_le hR (slotMean_le C i (fun z => product_le hR (bF z) z.2) z.1) z.2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter Index) ≤ mesh U)

omit [IsProbabilityMeasure ρ] in
private theorem reset_eq {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2) {R : Code → ℝ} (hRm : Measurable R)
    (hR : ∀ c, 0 < R c ∧ R c ≤ 1) {F : Code × Code → ℝ} (hF : Measurable F) (bF : ∀ z, |F z| ≤ 1)
    {σ f g : Field 2 → ℝ} (hσ : σ =ᵐ[μ.toMeasure] R ∘ C.x i) (hf : f =ᵐ[μ.toMeasure] fun φ => F (C.slot i φ))
    (hg : g =ᵐ[μ.toMeasure] μ.toMeasure[fun φ => σ φ * f φ | Footprint.J μ (closure (X ∪ Y))ᶜ]) :
    (fun φ => σ φ * g φ) =ᵐ[μ.toMeasure] fun φ => slotReset C i R F (C.slot i φ) := by
  have h₁ : μ.toMeasure[fun φ => σ φ * f φ | Footprint.J μ (closure (X ∪ Y))ᶜ] =ᵐ[μ.toMeasure]
      μ.toMeasure[fun φ => (fun z : Code × Code => R z.2 * F z) (C.slot i φ) |
        Footprint.J μ (closure (X ∪ Y))ᶜ] :=
    condExp_congr_ae (hσ.mul hf)
  filter_upwards [hσ, hg.trans (h₁.trans (slotMean_ae C i ((hRm.comp measurable_snd).mul hF)
    fun z => product_le hR (bF z) z.2).symm)] with φ h₂ h₃
  rw [h₂, h₃]
  rfl

include r hν hS ha hl hn hu hv in
theorem left_word {X Y Z : Set ℂ} (k : Ringed X Y Z) (hbY : Bornology.IsBounded Y)
    (hrXY : Regular ρ ν μ π G a (X ∪ Y)) (C : Codes μ X Y) {s : ℕ → Reading} {σ : Field 2 → ℝ} {R : Code → ℝ}
    (hs : Reads ρ π G a U Y s σ) (hRm : Measurable R) (hR : ∀ c, 0 < R c ∧ R c ≤ 1)
    (hσ : σ =ᵐ[μ.toMeasure] R ∘ C.x 0)
    (h : Law.op V (shrink a X Z Y) (shrink_bound a X Z Y) (Ultra.vector V Wave.state) =
      Magnetic.op V s (Ultra.vector V Wave.state)) (w : Word ρ π G a U C) :
    ∃ w' : Word ρ π G a U C, w'.F = slotReset C 0 R w.F ∧ w'.H = w.H ∧
      weighted V a X Z Y k.hole_ring (pairVector V a X Y k.disjoint w.b w.c) =
        pairVector V a X Y k.disjoint w'.b w'.c := by
  obtain ⟨e, g, he, hg, hact⟩ := weighted_pair r hν hS ha hl hn hu hv k.hole_ring k.disjoint k.ring_apart
    (.inl (k.bounded_hole.union hbY)) hrXY hs w.reads_b h
  refine ⟨{ w with
    b := fun i => Magnetic.multiply (s i) (e i)
    F := slotReset C 0 R w.F
    measurable_F := slotReset_measurable C 0 hRm w.measurable_F
    F_le := slotReset_le C 0 hR w.F_le
    f := fun φ => σ φ * g φ
    reads_b := hs.multiply r.mesh r.field (he.mono Set.subset_union_right)
    f_eq := reset_eq C 0 hRm hR w.measurable_F w.F_le hσ w.f_eq hg }, rfl, rfl, hact w.c w.g w.reads_c⟩

include r hν hS ha hl hn hu hv in
theorem right_word {X Y Z : Set ℂ} (k : Ringed Y X Z) (hbX : Bornology.IsBounded X)
    (hrXY : Regular ρ ν μ π G a (X ∪ Y)) (C : Codes μ X Y) {s : ℕ → Reading} {σ : Field 2 → ℝ} {R : Code → ℝ}
    (hs : Reads ρ π G a U X s σ) (hRm : Measurable R) (hR : ∀ c, 0 < R c ∧ R c ≤ 1)
    (hσ : σ =ᵐ[μ.toMeasure] R ∘ C.x 1)
    (h : Law.op V (shrink a Y Z X) (shrink_bound a Y Z X) (Ultra.vector V Wave.state) =
      Magnetic.op V s (Ultra.vector V Wave.state)) (w : Word ρ π G a U C) :
    ∃ w' : Word ρ π G a U C, w'.F = w.F ∧ w'.H = slotReset C 1 R w.H ∧
      weighted V a Y Z X k.hole_ring (pairVector V a X Y k.disjoint.symm w.b w.c) =
        pairVector V a X Y k.disjoint.symm w'.b w'.c := by
  obtain ⟨e, g, he, hg, hact⟩ := weighted_pair r hν hS ha hl hn hu hv k.hole_ring k.disjoint k.ring_apart
    (.inl (k.bounded_hole.union hbX)) (Set.union_comm X Y ▸ hrXY) hs w.reads_c h
  rw [Set.union_comm Y X] at hg
  refine ⟨{ w with
    c := fun i => Magnetic.multiply (s i) (e i)
    H := slotReset C 1 R w.H
    measurable_H := slotReset_measurable C 1 hRm w.measurable_H
    H_le := slotReset_le C 1 hR w.H_le
    g := fun φ => σ φ * g φ
    reads_c := hs.multiply r.mesh r.field (he.mono Set.subset_union_right)
    g_eq := reset_eq C 1 hRm hR w.measurable_H w.H_le hσ w.g_eq hg }, rfl, rfl, ?_⟩
  rw [pair_symm, hact w.b w.f w.reads_b, ← pair_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
