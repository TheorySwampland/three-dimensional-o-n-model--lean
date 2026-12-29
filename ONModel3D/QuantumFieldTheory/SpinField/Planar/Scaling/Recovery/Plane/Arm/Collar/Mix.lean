module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Event
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! A bounded function with a uniform modulus, applied to two readings of
one side, is again a reading of that side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (restrictBits)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Contact (planePosition)
open Hole (Reading)
open scoped Topology

/-- A bounded measurable function of two reals whose squared increments
are controlled by the increments of its arguments. -/
structure Rule (K : ℝ) (h : ℝ → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ K
  measurable : Measurable fun x : ℝ × ℝ => h x.1 x.2
  le_one : ∀ x y, |h x y| ≤ 1
  modulus : ∀ x y x' y', (h x y - h x' y')^2 ≤ K * (|x - x'| + |y - y'|)

/-- A reading of the side avoiding a region, together with its magnetic limit. -/
def Reads {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (π : ℕ → Ξ → SpinConfiguration 2)
    (G : Ξ → Field 2) (a : ℕ → Spacing) (U : Ultrafilter ℕ) (D : Set ℂ)
    (b : ℕ → Reading) (f : Field 2 → ℝ) : Prop :=
  (∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ D) ∧ Measurable[zeroRecord] f ∧
    (∀ φ, |f φ| ≤ 1) ∧ Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - f (G ξ))^2 ∂ρ) U (𝓝 0)

def mix (h : ℝ → ℝ → ℝ) (hh : ∀ x y, |h x y| ≤ 1) (b c : Reading) : Reading where
  s := b.s ∪ c.s
  f x := h (b.f (restrictBits Finset.subset_union_left x))
    (c.f (restrictBits Finset.subset_union_right x))
  le_one _ := hh _ _

theorem mix_value (h : ℝ → ℝ → ℝ) (hh : ∀ x y, |h x y| ≤ 1) (b c : Reading)
    (σ : SpinConfiguration 2) : (mix h hh b c).value σ = h (b.value σ) (c.value σ) := rfl

theorem mix_wave (h : ℝ → ℝ → ℝ) (hh : ∀ x y, |h x y| ≤ 1) (b c : Reading) {p : Index}
    (hb : b.s ⊆ Patch.total p) (hc : c.s ⊆ Patch.total p) (w) :
    (mix h hh b c).wave p w = h (b.wave p w) (c.wave p w) := by
  have hs : (mix h hh b c).s ⊆ Patch.total p := Finset.union_subset hb hc
  rw [Reading.wave,Reading.wave,Reading.wave,dite_eq_left hs,dite_eq_left hb,dite_eq_left hc]
  rfl

theorem eventually_fit (U : Filter ℕ) (b : ℕ → Reading) :
    ∀ᶠ p in mesh U, (b p.1).s ⊆ Patch.total p := by
  rw [Scaling.Equator.Loop.Time.Light.eventually_mesh]
  refine .of_forall fun i => ?_
  filter_upwards [Scaling.Equator.Plane.Limit.eventually_layer ((b i).s.image Prod.fst)] with n hn
  refine (eventually_all_finset (b i).s).mpr fun x hx => ?_
  filter_upwards [eventually_gt_atTop x.2] with k hk
  exact Scaling.Equator.Plane.mem_block.mpr ⟨hn (Finset.mem_image_of_mem _ hx),hk⟩

theorem integral_abs_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : Ω → ℝ} (hf : MemLp f 2 ρ) : ∫ x, |f x| ∂ρ ≤ √(∫ x, (f x)^2 ∂ρ) := by
  have h := Recovery.Separation.Transfer.product_bound hf (memLp_const (1 : ℝ))
  simpa using h

theorem sum_abs_le {ι : Type*} (s : Finset ι) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (h : ∑ i ∈ s, m i = 1) : ∑ i ∈ s, m i * |x i| ≤ √(∑ i ∈ s, m i * (x i)^2) := by
  apply Real.le_sqrt_of_sq_le
  have h' := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => m i * |x i|)
    (f := m) (g := fun i => m i * (x i)^2) (fun i _ => hm i)
    (fun i _ => mul_nonneg (hm i) (sq_nonneg _)) (fun i _ => le_of_eq (by rw [mul_pow,sq_abs]; ring))
  rwa [h,one_mul] at h'

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {D : Set ℂ} {b c : ℕ → Reading} {f g : Field 2 → ℝ}

omit [IsProbabilityMeasure ρ] in
theorem Reads.mem (h : Reads ρ π G a U D b f) : b ∈ side ρ π G a U D :=
  ⟨h.1,f,h.2.1,h.2.2.1,h.2.2.2⟩

omit [IsProbabilityMeasure ρ] in
theorem Reads.mono {E : Set ℂ} (h : Reads ρ π G a U D b f) (he : E ⊆ D) :
    Reads ρ π G a U E b f :=
  ⟨h.1.mono fun _ hi k hk hE => hi k hk (he hE),h.2⟩

omit [IsProbabilityMeasure ρ] in
theorem mem_reads (h : b ∈ side ρ π G a U D) : ∃ f, Reads ρ π G a U D b f := by
  obtain ⟨h,f,hf,hb,hl⟩ := h
  exact ⟨f,h,hf,hb,hl⟩

private theorem value_mem (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure) (b : ℕ → Reading) (i : ℕ) :
    MemLp (fun ξ => (b i).value (π i ξ)) 2 ρ :=
  MemLp.of_bound ((Scaling.Equator.Contact.Outer.Multiply.Magnetic.measurable_value (b i)).comp
    (hπ i).measurable).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le ((b i).le_one _))

private theorem limit_mem (hG : MeasurePreserving G ρ μ.toMeasure)
    (hf : Measurable[zeroRecord] f) (hb : ∀ φ, |f φ| ≤ 1) : MemLp (fun ξ => f (G ξ)) 2 ρ :=
  MemLp.of_bound ((hf.mono zeroRecord_le le_rfl).comp hG.measurable).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _))

theorem Reads.mix {K : ℝ} {h : ℝ → ℝ → ℝ} (hh : Rule K h)
    (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
    (hb : Reads ρ π G a U D b f) (hc : Reads ρ π G a U D c g) :
    Reads ρ π G a U D (fun i => Collar.mix h hh.le_one (b i) (c i)) (fun φ => h (f φ) (g φ)) := by
  refine ⟨?_,hh.measurable.comp (hb.2.1.prodMk hc.2.1),fun _ => hh.le_one _ _,?_⟩
  · filter_upwards [hb.1,hc.1] with i h₁ h₂ k hk
    exact (Finset.mem_union.mp hk).elim (h₁ k) (h₂ k)
  have hs := ((hb.2.2.2.sqrt.add hc.2.2.2.sqrt).const_mul K)
  simp only [Real.sqrt_zero,add_zero,mul_zero] at hs
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hs
  have h₁ := (value_mem hπ b i).sub (limit_mem hG hb.2.1 hb.2.2.1)
  have h₂ := (value_mem hπ c i).sub (limit_mem hG hc.2.1 hc.2.2.1)
  have i₁ : Integrable (fun ξ => |(b i).value (π i ξ) - f (G ξ)|) ρ := (h₁.integrable one_le_two).abs
  have i₂ : Integrable (fun ξ => |(c i).value (π i ξ) - g (G ξ)|) ρ := (h₂.integrable one_le_two).abs
  calc
    _ ≤ ∫ ξ, K * (|(b i).value (π i ξ) - f (G ξ)| + |(c i).value (π i ξ) - g (G ξ)|) ∂ρ :=
      integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((i₁.add i₂).const_mul K)
        (.of_forall fun ξ => hh.modulus _ _ _ _)
    _ = K * (∫ ξ, |(b i).value (π i ξ) - f (G ξ)| ∂ρ + ∫ ξ, |(c i).value (π i ξ) - g (G ξ)| ∂ρ) := by
      rw [integral_const_mul,integral_add i₁ i₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (integral_abs_le h₁) (integral_abs_le h₂)) hh.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
