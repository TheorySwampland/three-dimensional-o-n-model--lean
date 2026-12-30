module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal

/-! On a pair of one-sided readings, the reset acts by a conditional mean
with the thermal shrink factor on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Equator.Loop.Time.Light
open Collar (Reads predicted pairVector)
open Planar.Recovery.Plane.Arm.Diagonal (op_commute)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hscr : Opening.Buffer.Screens)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U) {X Y Z : Set ℂ}

include r hS hβ hscr hu hv in
/-- The reading of the hole is replaced by the shrink factor times a
conditional mean that depends only on the common record. -/
theorem weighted_pair (hz : Disjoint X Z) (hd : Disjoint X Y) (hZY : Disjoint Z Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrZ : Opening.Regular ρ β μ π G a (X ∪ Y)) {s b : ℕ → Reading} {σ f : Field 2 → ℝ}
    (hs : Reads ρ π G a U Y s σ) (hb : Reads ρ π G a U Y b f)
    (hshrink : Law.op V (shrink β a X Z Y) (shrink_bound β a X Z Y) (Ultra.vector V (Surface.state β)) =
      Magnetic.op V s (Ultra.vector V (Surface.state β))) :
    ∃ (e : ℕ → Reading) (g : Field 2 → ℝ), Reads ρ π G a U (X ∪ Y) e g ∧
      g =ᵐ[μ.toMeasure] μ.toMeasure[fun φ => σ φ * f φ | Footprint.J μ (closure (X ∪ Y))ᶜ] ∧
      ∀ (c : ℕ → Reading) (k : Field 2 → ℝ), Reads ρ π G a U X c k →
        weighted β V a X Z Y hz (pairVector β V a X Y hd b c) =
          pairVector β V a X Y hd (fun i => Magnetic.multiply (s i) (e i)) c := by
  have hprod := Collar.Reads.multiply r.mesh r.field hs hb
  let prod (i : ℕ) := Magnetic.multiply (s i) (b i)
  obtain ⟨e, g, hea, hgm, hgb, hge, hel, hef⟩ := Collar.forecast r hS hβ hscr hu hZ hrZ prod
    hprod.2.1 hprod.2.2.1 hprod.2.2.2
  have he : Reads ρ π G a U (X ∪ Y) e g := ⟨.of_forall hea, hgm, hgb, hel⟩
  refine ⟨e, g, he, hge, fun c k hc => ?_⟩
  let wb : Law.FunctionSpace := fun p => (b p.1).wave p
  have hwb : ∀ p w, |wb p w| ≤ 1 := fun p => (b p.1).abs_wave_le_one p
  let ω := Ultra.vector V (Surface.state β)
  let R := Ultra.vector V (Law.root β a X Y hd)
  let B := Law.op V (shrink β a X Z Y) (shrink_bound β a X Z Y)
  have h₁ : Law.op V (fun p w => shrink β a X Z Y p w * wb p w)
      (Law.product_bound _ _ (shrink_bound β a X Z Y) hwb) ω =
        Law.op V (fun p => (prod p.1).wave p) (fun p => (prod p.1).abs_wave_le_one p) ω := by
    rw [← Law.op_mul V (shrink β a X Z Y) wb (shrink_bound β a X Z Y) hwb, op_reading, op_reading, Magnetic.op_multiply,
      (Law.op_read V _ (shrink_bound β a X Z Y) b).eq, mul_apply_eq_comp, hshrink,
      ← mul_apply_eq_comp, (op_commute V b s).eq]
  have h₂ := predicted_state β (V := V) (a := a) (X ∪ Y) _ _ _ _ h₁
  have h₃ : Law.op V (predicted β a (X ∪ Y) fun p => (prod p.1).wave p)
      (predicted_bound β _ fun p => (prod p.1).abs_wave_le_one p) ω = Magnetic.op V e ω := by
    rw [← op_reading]
    exact (state_eq_iff β V _ _ _ _).mpr (hef.mono_left hv)
  have hoe : Law.Outside V a Y (fun p => (e p.1).wave p) :=
    reading_outside hv (he.mono Set.subset_union_right).1
  have h₄ := root_of_state β V a hd _ _ _ (fun p => (e p.1).abs_wave_le_one p)
    (predicted_outside β V a Set.subset_union_right _) hoe (h₂.trans h₃)
  have h₅ := root_of_state β V a hd _ _ (shrink_bound β a X Z Y) (fun p => (s p.1).abs_wave_le_one p)
    (shrink_outside β hz hd hZY) (reading_outside hv hs.1) hshrink
  rw [op_reading] at h₄ h₅
  have hroot := weighted_root β hz hd hZY wb (fun p => (c p.1).wave p) hwb
    (fun p => (c p.1).abs_wave_le_one p) (reading_outside hv hb.1) (reading_outside hv hc.1)
  rw [op_reading, op_reading] at hroot
  refine hroot.trans ?_
  rw [h₄]
  have hc₁ (b c : ℕ → Reading) (x) : Magnetic.op V b (Magnetic.op V c x) = Magnetic.op V c (Magnetic.op V b x) :=
    congrArg (fun T => T x) (op_commute V b c).eq
  have hc₂ (b : ℕ → Reading) (x) : B (Magnetic.op V b x) = Magnetic.op V b (B x) :=
    congrArg (fun T => T x) (Law.op_read V _ (shrink_bound β a X Z Y) b).eq
  change B (Magnetic.op V c (Magnetic.op V e R)) = _
  rw [hc₂, hc₂, show B R = Magnetic.op V s R from h₅, pairVector, Magnetic.op_multiply, mul_apply_eq_comp,
    hc₁ c e, hc₁ c s, hc₁ e s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
