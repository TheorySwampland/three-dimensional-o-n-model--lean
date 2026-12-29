module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Forecast
import Mathlib.Tactic.Ring

/-! A reset between two clips acts on products of one-sided readings. It
integrates the first reading against the shrink factor over the hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Collar (Reads predicted pairVector)
open scoped Topology

variable (V : Ultrafilter Index) (a : ℕ → Spacing) (X Z Y : Set ℂ)

/-- The controlled reset with a clip on each side. -/
def weighted (hz : Disjoint X Z) : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer :=
  Law.op V (clip a X Z Y) (clip_bound a X Z Y) * Ultra.operator V (reset a X Z hz) *
    Law.op V (clip a X Z Y) (clip_bound a X Z Y)

variable {V a X Z Y}

theorem shrink_outside (hz : Disjoint X Z) (hd : Disjoint X Y) (hZY : Disjoint Z Y) :
    Law.Outside V a Y (shrink a X Z Y) := by
  rw [shrink_balance a hz Y]
  exact balance_outside V a hd subset_rfl fun y hy h =>
    h.elim (fun h => Set.disjoint_left.mp hd h hy) fun h => Set.disjoint_left.mp hZY h hy

theorem weighted_root (hz : Disjoint X Z) (hd : Disjoint X Y) (hZY : Disjoint Z Y)
    (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1)
    (hof : Law.Outside V a Y f) (hog : Law.Outside V a X g) :
    weighted V a X Z Y hz (Law.op V f hf (Law.op V g hg (Ultra.vector V (Law.root a X Y hd)))) =
      Law.op V (shrink a X Z Y) (shrink_bound a X Z Y) (Law.op V g hg
        (Law.op V (predicted a (X ∪ Y) fun p w => shrink a X Z Y p w * f p w)
          (predicted_bound _ (Law.product_bound _ _ (shrink_bound a X Z Y) hf))
          (Ultra.vector V (Law.root a X Y hd)))) := by
  simp only [weighted, Law.op, mul_apply_eq_comp, Ultra.operator_vector]
  apply Ultra.vector_eq
  filter_upwards [hof, hog, shrink_outside (V := V) (a := a) hz hd hZY] with p h₁ h₂ h₃
  refine PiLp.ext fun w => ?_
  have hw := row_weighted a X Z Y hd hz p f g h₂ w
  have hav := average_predicted a X Y hd (fun p w => shrink a X Z Y p w * f p w) p
    (fun x y h => by rw [h₃ x y h, h₁ x y h]) w
  refine hw.trans ?_
  change (Law.row (shrink a X Z Y) p (Law.row g p (Law.row (average a X Y _) p
    ((Law.root a X Y hd).val p)))) w = (Law.row (shrink a X Z Y) p (Law.row g p
      (Law.row (predicted a (X ∪ Y) _) p ((Law.root a X Y hd).val p)))) w
  rw [Law.row_apply, Law.row_apply, Law.row_apply, Law.row_apply, Law.row_apply, Law.row_apply,
    Law.root_apply]
  refine congrArg (fun s : ℂ => (shrink a X Z Y p w : ℂ) * ((g p w : ℂ) * s)) ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hav]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)

include r hν hS ha hl hn hu hv in
/-- The reading of the hole is replaced by the shrink factor times a
conditional mean that depends only on the common record. -/
theorem weighted_pair (hz : Disjoint X Z) (hd : Disjoint X Y) (hZY : Disjoint Z Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrZ : Regular ρ ν μ π G a (X ∪ Y)) {s b : ℕ → Reading} {σ f : Field 2 → ℝ}
    (hs : Reads ρ π G a U Y s σ) (hb : Reads ρ π G a U Y b f)
    (hshrink : Law.op V (shrink a X Z Y) (shrink_bound a X Z Y) (Ultra.vector V Wave.state) =
      Magnetic.op V s (Ultra.vector V Wave.state)) :
    ∃ (e : ℕ → Reading) (g : Field 2 → ℝ), Reads ρ π G a U (X ∪ Y) e g ∧
      g =ᵐ[μ.toMeasure] μ.toMeasure[fun φ => σ φ * f φ | Footprint.J μ (closure (X ∪ Y))ᶜ] ∧
      ∀ (c : ℕ → Reading) (k : Field 2 → ℝ), Reads ρ π G a U X c k →
        weighted V a X Z Y hz (pairVector V a X Y hd b c) =
          pairVector V a X Y hd (fun i => Magnetic.multiply (s i) (e i)) c := by
  have hβ := hs.multiply r.mesh r.field hb
  let β (i : ℕ) := Magnetic.multiply (s i) (b i)
  obtain ⟨e, g, hea, hgm, hgb, hge, hel, hef⟩ := Collar.forecast r hν hS ha hl hn hu hZ hrZ β
    hβ.2.1 hβ.2.2.1 hβ.2.2.2
  have he : Reads ρ π G a U (X ∪ Y) e g := ⟨.of_forall hea, hgm, hgb, hel⟩
  refine ⟨e, g, he, hge, fun c k hc => ?_⟩
  let wb : Law.FunctionSpace := fun p => (b p.1).wave p
  have hwb : ∀ p w, |wb p w| ≤ 1 := fun p => (b p.1).abs_wave_le_one p
  let ω := Ultra.vector V Wave.state
  let R := Ultra.vector V (Law.root a X Y hd)
  let B := Law.op V (shrink a X Z Y) (shrink_bound a X Z Y)
  have h₁ : Law.op V (fun p w => shrink a X Z Y p w * wb p w)
      (Law.product_bound _ _ (shrink_bound a X Z Y) hwb) ω =
        Law.op V (fun p => (β p.1).wave p) (fun p => (β p.1).abs_wave_le_one p) ω := by
    rw [← Law.op_mul V (shrink a X Z Y) wb (shrink_bound a X Z Y) hwb, op_reading, op_reading, Magnetic.op_multiply,
      (Law.op_read V _ (shrink_bound a X Z Y) b).eq, mul_apply_eq_comp, hshrink,
      ← mul_apply_eq_comp, (Diagonal.op_commute V b s).eq]
  have h₂ := predicted_state (V := V) (a := a) (X ∪ Y) _ _ _ _ h₁
  have h₃ : Law.op V (predicted a (X ∪ Y) fun p => (β p.1).wave p)
      (predicted_bound _ fun p => (β p.1).abs_wave_le_one p) ω = Magnetic.op V e ω := by
    rw [← op_reading]
    exact (state_eq_iff V _ _ _ _).mpr (hef.mono_left hv)
  have hoe : Law.Outside V a Y (fun p => (e p.1).wave p) :=
    reading_outside hv (he.mono Set.subset_union_right).1
  have h₄ := root_of_state V a hd _ _ _ (fun p => (e p.1).abs_wave_le_one p)
    (predicted_outside V a Set.subset_union_right _) hoe (h₂.trans h₃)
  have h₅ := root_of_state V a hd _ _ (shrink_bound a X Z Y) (fun p => (s p.1).abs_wave_le_one p)
    (shrink_outside hz hd hZY) (reading_outside hv hs.1) hshrink
  rw [op_reading] at h₄ h₅
  have hroot := weighted_root hz hd hZY wb (fun p => (c p.1).wave p) hwb
    (fun p => (c p.1).abs_wave_le_one p) (reading_outside hv hb.1) (reading_outside hv hc.1)
  rw [op_reading, op_reading] at hroot
  refine hroot.trans ?_
  rw [h₄]
  have hc₁ (b c : ℕ → Reading) (x) : Magnetic.op V b (Magnetic.op V c x) = Magnetic.op V c (Magnetic.op V b x) :=
    congrArg (fun T => T x) (Diagonal.op_commute V b c).eq
  have hc₂ (b : ℕ → Reading) (x) : B (Magnetic.op V b x) = Magnetic.op V b (B x) :=
    congrArg (fun T => T x) (Law.op_read V _ (shrink_bound a X Z Y) b).eq
  change B (Magnetic.op V c (Magnetic.op V e R)) = _
  rw [hc₂, hc₂, show B R = Magnetic.op V s R from h₅, pairVector, Magnetic.op_multiply, mul_apply_eq_comp,
    hc₁ c e, hc₁ c s, hc₁ e s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
