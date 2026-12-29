module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Independent

/-! Full charge support and recovery from a nonempty overlap in the
physical plane. The auxiliary window is separated from the overlap
by the collar used in the physical split inclusion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Critical Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le origin localNet Hilbert)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)

include hS ha hl hn he

theorem standard_plane {A : Set ℂ} (ha' : IsOpen A) (hne : A.Nonempty)
    (hb : Bornology.IsBounded A) : StandardAt (N A) Ω := by
  have hcy := Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he
  have hext : Lower.Surface.ExteriorTest hν (nested_le U hW) (ht.mono_left hu) :=
    Lower.Duality.exterior_actual hν hW (ht.mono_left hu)
  exact ⟨hcy _ ha' hne,(hcy (closure A)ᶜ isClosed_closure.isOpen_compl
    (nonempty_compl.mpr hb.isCompact_closure.ne_univ)).mono
      (hext.apart ha' (disjoint_compl_left.mono_right subset_closure))⟩

theorem plane_fill {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    {A B : Set ℂ} (ha' : IsOpen A) (hb : IsOpen B) (hB : Bornology.IsBounded B)
    (hi : (A ∩ B).Nonempty) {L : VonNeumannAlgebra H} (hL : N A ≤ L)
    (hfixed : ∀ X ∈ N B, (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L) :
    N B ≤ L := by
  have hs {J : Set ℂ} := standard_plane hν hS ha hl hn hu hW ht he (A := J)
  have ht' := Light.Plane.localNet_mono hν (nested_le U hW) (ht.mono_left hu)
  have hI : Bornology.IsBounded (A ∩ B) := hB.subset inter_subset_right
  obtain ⟨E,hE,hne,hbE,hsep⟩ :=
    independent hν hS ha hl hn hu hW ht he (ha'.inter hb) hi hI
  exact fill hd hcompact hΩ (hs (ha'.inter hb) hi hI) (hs hE hne hbE)
    (fun u => hm u _ (ha'.inter hb)) (fun u => hm u _ hE) hsep
    (hs hb (hi.mono inter_subset_right) hB).2 (fun u => hm u _ hb)
    (ht' inter_subset_right) ((ht' inter_subset_left).trans hL) hfixed

theorem fill_exterior {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    {w : ℂ} {r : ℝ} (hr : 0 < r) {L : VonNeumannAlgebra H}
    (hstart : ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (Metric.closedBall w r)ᶜ).Nonempty ∧ N A ≤ L)
    (hfixed : ∀ x ∈ (Metric.closedBall w r)ᶜ,
      ∃ B : Set ℂ, IsOpen B ∧ x ∈ B ∧ Bornology.IsBounded B ∧
        ∀ X ∈ N B, (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L) :
    N (Metric.closedBall w r)ᶜ ≤ L := by
  have hg := (Recovery.Plane.Physical.generation hν hS ha hl hn hu hW ht he).generated
  refine hg.generate _ _ Metric.isClosed_closedBall.isOpen_compl
    (exterior_cover hr (fun A => N A ≤ L) hstart ?_)
  intro x hx
  obtain ⟨B,hB,hxB,hb,hf⟩ := hfixed x hx
  refine ⟨B,hB,hxB,fun A hA hi hL => ?_⟩
  exact plane_fill hν hS ha hl hn hu hW ht he hd hcompact hΩ hm hA hB hb hi hL hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
