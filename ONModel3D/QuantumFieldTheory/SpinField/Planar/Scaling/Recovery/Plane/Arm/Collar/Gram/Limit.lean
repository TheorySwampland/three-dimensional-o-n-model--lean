module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Event
import Mathlib.Tactic.Linarith

/-! Products of bounded convergent readings, and limits taken first over
the volume and digits and then over the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Contact.Outer.Multiply
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Hole (Reading)
open scoped Topology

theorem mesh_of_rows {U : Filter ℕ} {F : Index → ℝ} {L : ℕ → ℝ} {l : ℝ}
    (h : ∀ i, Tendsto (fun nk : ℕ × ℕ => F (i,nk)) (atTop.curry atTop) (𝓝 (L i)))
    (hL : Tendsto L U (𝓝 l)) : Tendsto F (mesh U) (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (Scaling.Equator.Loop.Time.Light.eventually_mesh).mpr ?_
  filter_upwards [(Metric.tendsto_nhds.mp hL) _ (half_pos hε)] with i hi
  refine (eventually_curry_iff.mp ((Metric.tendsto_nhds.mp (h i)) _ (half_pos hε))).mono
    fun n hn => hn.mono fun k hk => ?_
  exact (dist_triangle _ (L i) _).trans_lt (by linarith only [hi,hk])

theorem mul_close {x y x' y' : ℝ} (hy : |y| ≤ 1) (hx' : |x'| ≤ 1) :
    |x * y - x' * y'| ≤ |x - x'| + |y - y'| := by
  have h : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx'

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

theorem integral_mul_limit {ι : Type*} {l : Filter ι} {F H : ι → Ξ → ℝ} {f h : Ξ → ℝ}
    (hF : ∀ i, MemLp (F i) 2 ρ) (hH : ∀ i, MemLp (H i) 2 ρ) (hf : MemLp f 2 ρ) (hh : MemLp h 2 ρ)
    (bH : ∀ i x, |H i x| ≤ 1) (bf : ∀ x, |f x| ≤ 1)
    (h₁ : Tendsto (fun i => ∫ x, (F i x - f x)^2 ∂ρ) l (𝓝 0))
    (h₂ : Tendsto (fun i => ∫ x, (H i x - h x)^2 ∂ρ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x * H i x ∂ρ) l (𝓝 (∫ x, f x * h x ∂ρ)) := by
  have hs := h₁.sqrt.add h₂.sqrt
  simp only [Real.sqrt_zero,add_zero] at hs
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hs
  have i₁ : Integrable (fun x => F i x * H i x) ρ := (hF i).integrable_mul (hH i)
  have i₂ : Integrable (fun x => f x * h x) ρ := hf.integrable_mul hh
  have j₁ := ((hF i).sub hf).integrable one_le_two
  have j₂ := ((hH i).sub hh).integrable one_le_two
  rw [Real.dist_eq,← integral_sub i₁ i₂]
  calc
    _ ≤ ∫ x, |F i x * H i x - f x * h x| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (|F i x - f x| + |H i x - h x|) ∂ρ :=
      integral_mono (i₁.sub i₂).abs (j₁.abs.add j₂.abs) fun x => mul_close (bH i x) (bf x)
    _ = ∫ x, |F i x - f x| ∂ρ + ∫ x, |H i x - h x| ∂ρ := integral_add j₁.abs j₂.abs
    _ ≤ _ := add_le_add (integral_abs_le ((hF i).sub hf)) (integral_abs_le ((hH i).sub hh))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {D : Set ℂ} {b c : ℕ → Reading} {f g : Field 2 → ℝ}

omit [IsProbabilityMeasure ρ] in
theorem reading_memLp [IsFiniteMeasure ρ] (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)
    (b : ℕ → Reading) (i : ℕ) : MemLp (fun ξ => (b i).value (π i ξ)) 2 ρ :=
  MemLp.of_bound ((Magnetic.measurable_value (b i)).comp (hπ i).measurable).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le ((b i).le_one _))

theorem limit_memLp (hG : MeasurePreserving G ρ μ.toMeasure)
    (hf : Measurable[zeroRecord] f) (hb : ∀ φ, |f φ| ≤ 1) : MemLp (fun ξ => f (G ξ)) 2 ρ :=
  MemLp.of_bound ((hf.mono zeroRecord_le le_rfl).comp hG.measurable).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _))

/-- The product of two readings of one side has the product limit. -/
theorem Reads.multiply (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)
    (hG : MeasurePreserving G ρ μ.toMeasure)
    (hb : Reads ρ π G a U D b f) (hc : Reads ρ π G a U D c g) :
    Reads ρ π G a U D (fun i => Magnetic.multiply (b i) (c i)) (fun φ => f φ * g φ) := by
  refine ⟨?_,hb.2.1.mul hc.2.1,fun φ => ?_,?_⟩
  · filter_upwards [hb.1,hc.1] with i h₁ h₂ k hk
    exact (Finset.mem_union.mp hk).elim (h₁ k) (h₂ k)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc.2.2.1 φ)).trans (hb.2.2.1 φ)
  have hs := (hb.2.2.2.add hc.2.2.2).const_mul 2
  simp only [add_zero,mul_zero] at hs
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hs
  have i₁ : Integrable (fun ξ => ((b i).value (π i ξ) - f (G ξ))^2) ρ :=
    ((reading_memLp hπ b i).sub (limit_memLp hG hb.2.1 hb.2.2.1)).integrable_sq
  have i₂ : Integrable (fun ξ => ((c i).value (π i ξ) - g (G ξ))^2) ρ :=
    ((reading_memLp hπ c i).sub (limit_memLp hG hc.2.1 hc.2.2.1)).integrable_sq
  calc
    _ ≤ ∫ ξ, 2 * (((b i).value (π i ξ) - f (G ξ))^2 + ((c i).value (π i ξ) - g (G ξ))^2) ∂ρ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((i₁.add i₂).const_mul 2)
        (.of_forall fun ξ => ?_)
      have h := mul_close (x := (b i).value (π i ξ)) (y := (c i).value (π i ξ)) (y' := g (G ξ))
        ((c i).le_one _) (hb.2.2.1 (G ξ))
      change ((b i).value (π i ξ) * (c i).value (π i ξ) - f (G ξ) * g (G ξ))^2 ≤ _
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
      nlinarith only [sq_nonneg (|(b i).value (π i ξ) - f (G ξ)| - |(c i).value (π i ξ) - g (G ξ)|),
        sq_abs ((b i).value (π i ξ) - f (G ξ)),sq_abs ((c i).value (π i ξ) - g (G ξ))]
    _ = _ := by rw [integral_const_mul,integral_add i₁ i₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
