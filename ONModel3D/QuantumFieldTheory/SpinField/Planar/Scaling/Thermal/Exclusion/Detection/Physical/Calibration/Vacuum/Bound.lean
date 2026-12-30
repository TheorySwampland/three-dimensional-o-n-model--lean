module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Support
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior
import Mathlib.Tactic.Linarith

/-! Keep the given interior partition in the posterior quotient
estimate, and number its cells before passing to the square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert realize origin localNet)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Collar (pairVector Reads predicted)
open Planar.Recovery.Plane.Hole (Reading)
open scoped Topology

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
    {X Y : Set ℂ}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu

open Equator.Loop.Time
open Planar.Recovery.Plane.Arm.Collar

include r hν hS ha hl hn hu hW ht he in
theorem approximation (e : Annulus.Exhaustion ρ ν μ π G a X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (u s : Fin m → ℕ → Reading) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ i in U, Partition (fun j => u j i)) ∧
      (∀ j, u j ∈ side ρ π G a U Y) ∧ (∀ j, s j ∈ side ρ π G a U X) ∧
      ‖Ultra.vector V Wave.state - (C : ℂ) • ∑ j, Magnetic.op V (u j)
        (Magnetic.op V (s j) (Ultra.vector V (Law.root a X Y e.disjoint)))‖ ≤ ε := by
  have hi := Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  have hv := nested_le U hW
  have hε' : 0 < ε^2/2 := by positivity
  obtain ⟨I,_,_,u,f,hread,hlab⟩ := labels r hν hS ha hl hn hu ht he hi e.interior e.bounded e.apart hε'
  let N : ℝ := Fintype.card I
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let q := min 1 (ε^2/2/(N+1))
  have hq : 0 < q := lt_min zero_lt_one (by positivity)
  have hq₁ : q ≤ 1 := min_le_left _ _
  have hqN : q * N ≤ ε^2/2 := by
    have h : q * (N+1) ≤ ε^2/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [h,hq]
  choose c c' hc hcm hcb _ hcl hcf using fun j =>
    forecast r hν hS ha hl hn hu (.inl e.bounded) e.regular (u j) (hread j).1.2.1 (hread j).1.2.2.1 (hread j).1.2.2.2
  choose v v' hea hem heb _ hel hef using fun j =>
    forecast r hν hS ha hl hn hu (.inr e.ring) e.joint (u j) (hread j).1.2.1 (hread j).1.2.2.1 (hread j).1.2.2.2
  have hrule := rule_quotient hq hq₁
  let s (j : I) (i : ℕ) := mix (quotient q) hrule.le_one (c j i) (v j i)
  have hsr (j : I) : Reads ρ π G a U X (s j) (fun φ => quotient q (c' j φ) (v' j φ)) :=
    Reads.mix hrule r.mesh r.field
      ⟨.of_forall (hc j),hcm j,hcb j,hcl j⟩
      ⟨.of_forall fun i k hk hX => hea j i k hk (Or.inl hX),hem j,heb j,hel j⟩
  let T (j : I) := Collar.gap (fun p w => quotient q (predicted a X (fun p => (u j p.1).wave p) p w)
    (predicted a (X ∪ Y) (fun p => (u j p.1).wave p) p w)) (s j)
  have hT (j : I) : Tendsto (T j) V (𝓝 0) := (gap_mix hrule (hcf j) (hef j)).mono_left hv
  let l := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,u ∘ l,s ∘ l,(√q)⁻¹,inv_nonneg.mpr (Real.sqrt_nonneg _),?_,
    fun j => (hread (l j)).1.mem,fun j => (hsr (l j)).mem,?_⟩
  · exact (from_waves u (hlab.mono fun _ ⟨g,_,h,_⟩ => ⟨g,h⟩)).mono fun _ h => h.relabel l
  let R := Ultra.vector V (Law.root a X Y e.disjoint)
  have heq : (∑ j : Fin (Fintype.card I), Magnetic.op V ((u ∘ l) j)
      (Magnetic.op V ((s ∘ l) j) R)) = ∑ j, Magnetic.op V (u j) (Magnetic.op V (s j) R) :=
    Fintype.sum_equiv l _ _ fun _ => rfl
  change ‖Ultra.vector V Wave.state - (((√q)⁻¹ : ℝ) : ℂ) • ∑ j, Magnetic.op V ((u ∘ l) j)
    (Magnetic.op V ((s ∘ l) j) R)‖ ≤ ε
  rw [heq]
  unfold R
  rw [← vector_approximant]
  rw [← map_sub]
  have hbound : Tendsto (fun p => √(ε^2/2 + q*N) + (√q)⁻¹ * ∑ j, √(T j p)) V
      (𝓝 (√(ε^2/2 + q*N))) := by
    have h := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (hT j).sqrt
    simpa only [Real.sqrt_zero,Finset.sum_const_zero,mul_zero,add_zero] using
      (h.const_mul (√q)⁻¹).const_add (√(ε^2/2 + q*N))
  have hfit : ∀ᶠ p in (V : Filter Index), ∀ j, (s j p.1).s ⊆ Patch.total p ∧
      ∀ k ∈ (s j p.1).s, Contact.planePosition (a p.1) k.1 ∉ X := by
    refine eventually_all.mpr fun j => ((eventually_fit U (s j)).filter_mono hv).and
      (.of_forall fun p k hk => ?_)
    exact (Finset.mem_union.mp hk).elim (hc j p.1 k) fun h hX => hea j p.1 k h (Or.inl hX)
  refine (le_of_tendsto_of_tendsto (Light.Ultra.norm_vector V _) hbound ?_).trans ?_
  · filter_upwards [hlab.filter_mono hv,hfit] with p hp hs
    obtain ⟨g,hg,hw,hdef⟩ := hp
    have hside (j : I) : ∃ k : UniqueCFT.Entropy.Pattern (Patch.total p \ Law.bits a X p) → ℝ,
        ∀ w, (s j p.1).wave p w = k (rest (Law.bits a X p) w) := by
      obtain ⟨k,_,hk⟩ := wave_outside a X (s j p.1) p (hs j).2
      exact ⟨k,hk⟩
    have h := vector_bound (Scaling.Equator.Plane.data (Scaling.Equator.Plane.sample p.2.1))
      (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p e.disjoint) g hg hq
      (fun j w => (s j p.1).wave p w) hside
    have hnorm : ‖(Light.Wave.state - approximant a X Y e.disjoint u s (√q)⁻¹).val p‖ =
        √(∑ w : Law.Words p, (√(Law.mass p w) - (√q)⁻¹ *
          (∑ j, (if g w = j then (1:ℝ) else 0) * (s j p.1).wave p w) *
            √(Law.reference a X Y p w))^2) := by
      rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => ?_)
      have hc : ((Light.Wave.state - approximant a X Y e.disjoint u s (√q)⁻¹).val p).ofLp w =
          ((√(Law.mass p w) : ℝ) : ℂ) - ((approximant a X Y e.disjoint u s (√q)⁻¹).val p).ofLp w := rfl
      rw [hc,approximant_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      simp only [hw]
    rw [hnorm]
    refine h.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add hdef le_rfl))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt (le_of_eq ?_))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))))
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwave : (u j p.1).wave p = fun v => if g v = j then 1 else 0 := funext (hw j)
    have h₁ : posterior (Scaling.Equator.Plane.data (Scaling.Equator.Plane.sample p.2.1))
        (Law.bits_le a X p) g j w = predicted a X (fun p => (u j p.1).wave p) p w := by
      rw [predicted,hwave]
      rfl
    have h₂ : posterior (Scaling.Equator.Plane.data (Scaling.Equator.Plane.sample p.2.1))
        (Finset.union_subset (Law.bits_le a X p) (Law.bits_le a Y p)) g j w =
        predicted a (X ∪ Y) (fun p => (u j p.1).wave p) p w := by
      rw [posterior_congr _ (Law.bits_union a X Y p).symm _ (Law.bits_le a (X ∪ Y) p),predicted,hwave]
      rfl
    rw [h₁,h₂]
  · refine Real.sqrt_le_iff.mpr ⟨hε.le,?_⟩
    linarith only [hqN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum
end
