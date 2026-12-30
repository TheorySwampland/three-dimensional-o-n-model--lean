module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Local.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Local.Space

/-! Uniform absolute continuity of the original, unshifted
experiment on the full local table around the face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Dominates)
open Wall.Separation.Patch.Density.Retreat (AtSite Loaded Clearance compact_slab)
open Stress.Fixed.Shell.Slide (ratioCost upper lower)
open PhaseDiagram.Pressure (box_mem_iff)
open Detection.Positive.Axial (origin far)
open Recovery (location)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t w s δ : ℝ} {m : ℕ}

open Wall (vacuum Pair)
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Label)
open Selection.Threshold (Fiber)

variable {Γ : Type*} [AddCommGroup Γ] {P : Fiber}
    {H : Signed.Sector P Γ}
    {k : Label Γ} {L : Filter (ℕ × ℕ)}
    {U : Filter ℕ} {A : ℝ → Frame P U} {D : Label Γ → Requirement P U u}
    {T : H.Family A D}

private theorem space_for_endpoints {X : Pair} {B : ℝ} {r v b d : ℕ}
    (h₁ : AtSite r B 0 X.Y) (h₂ : AtSite r B (origin v) X.X)
    (hb : cost*r ≤ b) (hd : b ≤ d) (hv : d ≤ v) :
    Loaded 2 (32*r) (d+(ratioCost*(2*r):ℕ)) 0 (origin v) r B X ∧
    Clearance (32*r) b d (d+(ratioCost*(2*r):ℕ)) r := by
  rw [cost,Nat.add_mul,Nat.mul_assoc] at hb
  refine ⟨⟨h₁,h₂,by simp,?_⟩,?_,by exact_mod_cast hd,le_rfl⟩
  · rw [origin,Pi.single_eq_same]
    omega
  exact_mod_cast hb

theorem local_dominates (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 16*w < t)
    (hs : outsideRadius w s < 3*w) (hm : 4*t < far m) (hr : Ready T k m)
    (hl : L ≤ atTop.curry U) (hu : U ≤ atTop) (a : Label Γ) :
    Dominates L (localBox h t w s ∘ Prod.snd) (fun _ => vacuum)
      (fun z => (fieldMeasure (pairs T k m z a.val)).toMeasure) := by
  have ht' : 0 < t := by linarith
  obtain ⟨δ,hδ,hd,hc⟩ := room ht'
  obtain ⟨q,hq⟩ := steps h ht' hm hδ hc
  have hj : Tendsto Prod.snd L atTop :=
    (tendsto_snd.mono_left (hl.trans curry_le_prod)).mono_right hu
  have hn := h.strict.tendsto_atTop.mono_left hu
  obtain ⟨B,hB,hp⟩ := endpoints hr hn hl ht' (by linarith : 2*t < far m) hδ hd a
  let r (z : ℕ × ℕ) := ⌊δ*u z.2⌋₊
  let b (z : ℕ × ℕ) := ⌊t/2*u z.2⌋₊
  let d (z : ℕ × ℕ) := ⌊2*t*u z.2⌋₊
  let e (z : ℕ × ℕ) : ℤ := d z+(ratioCost*(2*r z):ℕ)
  let y (z : ℕ × ℕ) := origin (2^m*u z.2)
  have hz : Tendsto r L atTop :=
    (tendsto_nat_floor_mul_atTop _ hδ).comp (h.strict.tendsto_atTop.comp hj)
  have hh : ∀ᶠ z in L,
      Loaded 2 (32*r z) (e z) 0 (y z) (r z) B (pairs T k m z a.val) ∧
      Clearance (32*r z) (b z) (d z) (e z) (r z) := by
    filter_upwards [hp,hj.eventually hq] with z hx hs'
    exact space_for_endpoints hx.1 hx.2 hs'.1 hs'.2.1 hs'.2.2.1
  refine compact_slab (q := q) (c := fun z => (d z : ℤ)) Current.bounded_twist
    (show (2:Fin 3) ≠ 0 by decide) hB hz hz (hh.mono fun _ h => h.1)
    (hh.mono fun _ h => h.2) ?_ ?_
  · filter_upwards [hj.eventually (local_slab h hw ht hs)] with z hw'
    exact ⟨hw'.1,hw'.2.1⟩
  filter_upwards [hj.eventually (local_slab h hw ht hs),hj.eventually hq] with z hw' hs'
  have hh : (d z : ℤ) + 32*r z ≤ (q*r z:ℕ) := by exact_mod_cast hs'.2.2.2
  exact ⟨hw'.2.2,by simpa using hh,by simpa [y,origin,Pi.single_apply] using hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
