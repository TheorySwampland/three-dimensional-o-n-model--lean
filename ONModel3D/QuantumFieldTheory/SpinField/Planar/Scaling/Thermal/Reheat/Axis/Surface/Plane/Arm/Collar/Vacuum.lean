module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum.Approximant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The true thermal vacuum is a limit of finite sums of products of nonnegative readings on the two sides of the conditional root. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Scaling.Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane.Arm (side)
open Recovery.Plane.Hole (Reading)
open Law (root)
open Planar.Recovery.Plane.Arm.Intersection (closed applied ops)
open NonGaussian (betaChi)
open scoped Topology

private theorem posterior_congr {α I : Type} [DecidableEq α] [DecidableEq I] {D A B : Finset α}
    (m : ProbabilityMeasure (α → Bool)) (h : A = B) (hA : A ⊆ D) (hB : B ⊆ D)
    (f : UniqueCFT.Entropy.Pattern D → I) (i : I) (w) :
    posterior m hA f i w = posterior m hB f i w := by
  subst h
  rfl

theorem approximate {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Opening.Expands r)
    (hcorner : Guard.Corner) (hsc : Opening.Buffer.Screens)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrZ : Opening.Regular ρ β μ π G a (X ∪ Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (u s : I → ℕ → Reading) (f g : I → Field 2 → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ j, Reads ρ π G a U Y (u j) (f j) ∧ ∀ φ, 0 ≤ f j φ) ∧
      (∀ j, Reads ρ π G a U X (s j) (g j) ∧ ∀ φ, 0 ≤ g j φ) ∧
      ‖Light.Ultra.vector V (Surface.state β) - Light.Ultra.vector V (approximant β a X Y hd u s C)‖ ≤ ε := by
  have hε' : 0 < ε^2/2 := by positivity
  obtain ⟨I,_,_,u,f,hread,hlab⟩ := labels r hS h hu ht he hi hcorner hsc hoX hbX hXY hε'
  let N : ℝ := Fintype.card I
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let q := min 1 (ε^2/2/(N+1))
  have hq : 0 < q := lt_min zero_lt_one (by positivity)
  have hq₁ : q ≤ 1 := min_le_left _ _
  have hqN : q * N ≤ ε^2/2 := by
    have h : q * (N+1) ≤ ε^2/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [h,hq]
  choose c c' hc hcm hcb _ hcl hcf using fun j =>
    forecast r hS h hsc hu (.inl hbX) hrX (u j) (hread j).1.2.1 (hread j).1.2.2.1 (hread j).1.2.2.2
  choose e e' hea hem heb _ hel hef using fun j =>
    forecast r hS h hsc hu hZ hrZ (u j) (hread j).1.2.1 (hread j).1.2.2.1 (hread j).1.2.2.2
  have hrule := rule_quotient hq hq₁
  let s (j : I) (i : ℕ) := mix (quotient q) hrule.le_one (c j i) (e j i)
  have hsr (j : I) : Reads ρ π G a U X (s j) (fun φ => quotient q (c' j φ) (e' j φ)) :=
    Collar.Reads.mix hrule r.mesh r.field
      ⟨.of_forall (hc j),hcm j,hcb j,hcl j⟩
      ⟨.of_forall fun i k hk hX => hea j i k hk (Or.inl hX),hem j,heb j,hel j⟩
  let T (j : I) := gap β (fun p w => quotient q (predicted β a X (fun p => (u j p.1).wave p) p w)
    (predicted β a (X ∪ Y) (fun p => (u j p.1).wave p) p w)) (s j)
  have hT (j : I) : Tendsto (T j) V (𝓝 0) := (gap_mix β hrule (hcf j) (hef j)).mono_left hv
  refine ⟨I,inferInstance,u,s,f,_,(√q)⁻¹,inv_nonneg.mpr (Real.sqrt_nonneg _),hread,
    fun j => ⟨hsr j,fun _ => quotient_nonneg _ _ _⟩,?_⟩
  rw [← map_sub]
  have hbound : Tendsto (fun p => √(ε^2/2 + q*N) + (√q)⁻¹ * ∑ j, √(T j p)) V
      (𝓝 (√(ε^2/2 + q*N))) := by
    have h := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (hT j).sqrt
    simpa only [Real.sqrt_zero,Finset.sum_const_zero,mul_zero,add_zero] using
      (h.const_mul (√q)⁻¹).const_add (√(ε^2/2 + q*N))
  have hfit : ∀ᶠ p in (V : Filter Index), ∀ j, (s j p.1).s ⊆ Patch.total p ∧
      ∀ k ∈ (s j p.1).s, Recovery.Plane.Contact.planePosition (a p.1) k.1 ∉ X := by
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
    have h := vector_bound (Scaling.Equator.Plane.data (Surface.sample (β p.1) p.2.1))
      (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd) g hg hq
      (fun j w => (s j p.1).wave p w) hside
    have hnorm : ‖((Surface.state β) - approximant β a X Y hd u s (√q)⁻¹).val p‖ =
        √(∑ w : Law.Words p, (√(Law.mass β p w) - (√q)⁻¹ *
          (∑ j, (if g w = j then (1:ℝ) else 0) * (s j p.1).wave p w) *
            √(Law.reference β a X Y p w))^2) := by
      rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => ?_)
      have hc : (((Surface.state β) - approximant β a X Y hd u s (√q)⁻¹).val p).ofLp w =
          ((√(Law.mass β p w) : ℝ) : ℂ) - ((approximant β a X Y hd u s (√q)⁻¹).val p).ofLp w := rfl
      rw [hc,approximant_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      simp only [hw]
    rw [hnorm]
    refine h.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add hdef le_rfl))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt (le_of_eq ?_))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))))
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwave : (u j p.1).wave p = fun v => if g v = j then 1 else 0 := funext (hw j)
    have h₁ : posterior (Scaling.Equator.Plane.data (Surface.sample (β p.1) p.2.1))
        (Law.bits_le a X p) g j w = predicted β a X (fun p => (u j p.1).wave p) p w := by
      rw [predicted,hwave]
      rfl
    have h₂ : posterior (Scaling.Equator.Plane.data (Surface.sample (β p.1) p.2.1))
        (Finset.union_subset (Law.bits_le a X p) (Law.bits_le a Y p)) g j w =
        predicted β a (X ∪ Y) (fun p => (u j p.1).wave p) p w := by
      rw [posterior_congr _ (Law.bits_union a X Y p).symm _ (Law.bits_le a (X ∪ Y) p),predicted,hwave]
      rfl
    rw [h₁,h₂]
  · refine Real.sqrt_le_iff.mpr ⟨hε.le,?_⟩
    linarith only [hqN]

/-- The true vacuum belongs to the closed span of the two-sided products. -/
theorem vacuum_mem {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hi : Opening.Expands r) (hcorner : Guard.Corner) (hsc : Opening.Buffer.Screens)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrZ : Opening.Regular ρ β μ π G a (X ∪ Y)) :
    let V := Light.Plane.nested U W
    Light.Ultra.vector V (Surface.state β) ∈
      closed (applied (ops V (side ρ π G a U Y)) (applied (ops V (side ρ π G a U X))
        {Light.Ultra.vector V (root β a X Y hd)})) := by
  intro V
  change _ ∈ (Submodule.span ℂ _).topologicalClosure
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨I,_,u,s,f,g,C,_,hf,hg,h⟩ := approximate r hS h hu ht he hi hcorner hsc
    (Light.Plane.nested_le U hW) hoX hbX hXY hd hZ hrX hrZ (half_pos hε)
  refine ⟨_,?_,(dist_eq_norm _ _).trans_lt (h.trans_lt (half_lt_self hε))⟩
  rw [vector_approximant]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ?_)
  exact ⟨_,⟨u j,(hf j).1.mem,rfl⟩,_,⟨_,⟨s j,(hg j).1.mem,rfl⟩,_,rfl,rfl⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
