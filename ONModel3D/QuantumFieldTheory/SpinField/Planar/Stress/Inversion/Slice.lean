module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Fusion
import NonzeroQFT.AngularDensityUniqueness

/-! At fixed positive relative aperture the magnetic readings are
continuous near separated configurations. No continuity at zero
aperture is asserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open StressTensor.Primary (SliceContinuous ends_distinct)

variable {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ}
    {x a b u e : Point 2} {y : Config 2 n} {s t : ℝ}

def Regular (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n l, ContinuousOn (G n l) {x | Function.Injective x}

theorem eventually_head (h : Function.Injective (Fin.cons x y)) :
    ∀ᶠ z in 𝓝 x, Function.Injective (Fin.cons z y) := by
  obtain ⟨hx, hy⟩ := Fin.cons_injective_iff.mp h
  filter_upwards [(Set.finite_range y).isClosed.isOpen_compl.mem_nhds hx] with z hz
  exact Fin.cons_injective_iff.mpr ⟨hz, hy⟩

theorem head_cont (hr : Regular G) (h : Function.Injective (Fin.cons x y))
    (l : Fin (n + 1) → Fin 2 ⊕ Tensor) :
    ContinuousAt (fun z : Point 2 => G (n + 1) l (Fin.cons z y)) x := by
  have hc : Continuous fun z : Point 2 => (Fin.cons z y : Config 2 (n + 1)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases
    · exact continuous_id
    · exact continuous_const
  exact (hr _ l _ h).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt, eventually_head h⟩)

theorem injective_pair (ha : Function.Injective (Fin.cons a y))
    (hb : Function.Injective (Fin.cons b y)) (hab : a ≠ b) :
    Function.Injective (Fin.cons a (Fin.cons b y)) := by
  apply Fin.cons_injective_iff.mpr
  refine ⟨?_, hb⟩
  rintro ⟨i, hi⟩
  cases i using Fin.cases with
  | zero => exact hab hi.symm
  | succ j => exact (Fin.cons_injective_iff.mp ha).1 ⟨j, hi⟩

theorem eventually_pair (h : Function.Injective (Fin.cons x y)) (hu : radius u = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Function.Injective (Fin.cons (x + r • u) (Fin.cons (x - r • u) y)) := by
  have ht : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).smul_const u)
  have hp := ht.const_add x
  have hm := ht.const_sub x
  rw [add_zero] at hp
  rw [sub_zero] at hm
  filter_upwards [self_mem_nhdsWithin, hp.eventually (eventually_head h),
    hm.eventually (eventually_head h)] with r hr h₁ h₂
  exact injective_pair h₁ h₂ (ends_distinct hu x hr)

private theorem continuous_reading (hr : Regular G) (hs : 0 < s) (ht : 0 < t)
    (hp : Function.Injective (Fin.cons (s • u + (s * t) • e) y))
    (hm : Function.Injective (Fin.cons (s • u - (s * t) • e) y))
    (he : radius e = 1) (l : Fin n → Fin 2 ⊕ Tensor) (Δ B : ℝ) :
    ContinuousAt (fun r => reading G Δ B l y u e r t) s := by
  let ps : ℝ → Config 2 (n + 2) := fun r =>
    Fin.cons (r • u + (r * t) • e) (Fin.cons (r • u - (r * t) • e) y)
  have hinj : Function.Injective (ps s) := injective_pair hp hm (ends_distinct he _ (mul_pos hs ht))
  have hc : Continuous ps := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [ps, Fin.cons_zero]
      fun_prop
    | succ j =>
      cases j using Fin.cases
      · simp only [ps, Fin.cons_succ, Fin.cons_zero]
        fun_prop
      · exact continuous_const
  have hcont (i : Fin 2) : ContinuousAt (fun r =>
      G (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l)) (ps r)) s :=
    ((hr _ _).continuousAt ((isOpen_setOf_injective_config 2 (n + 2)).mem_nhds hinj)).comp
      hc.continuousAt
  have ht' : ContinuousAt (fun r : ℝ => (2 * (r * t)) ^ (2 * Δ)) s :=
    (continuousAt_const.mul (continuousAt_id.mul continuousAt_const)).rpow_const
      (Or.inl ((mul_pos zero_lt_two (mul_pos hs ht)).ne'))
  have hsum : ContinuousAt (fun r => ∑ i : Fin 2,
      G (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l)) (ps r)) s := by
    simp only [Fin.sum_univ_two]
    exact (hcont 0).add (hcont 1)
  exact continuousAt_const.mul (((ht'.div_const 2).mul hsum).sub continuousAt_const)

theorem reading_cont (hr : Regular G) (hs : 0 < s)
    (hx : Function.Injective (Fin.cons (s • u) y)) (he : radius e = 1)
    (l : Fin n → Fin 2 ⊕ Tensor) (Δ B : ℝ) :
    SliceContinuous (reading G Δ B l y u e) s := by
  have hp : Continuous (fun z : ℝ × ℝ => z.1 • u + (z.1 * z.2) • e) := by fun_prop
  have hm : Continuous (fun z : ℝ × ℝ => z.1 • u - (z.1 * z.2) • e) := by fun_prop
  have h₁ := hp.tendsto (s, 0)
  have h₂ := hm.tendsto (s, 0)
  simp only [mul_zero, zero_smul, add_zero, sub_zero] at h₁ h₂
  filter_upwards [h₁.eventually (eventually_head hx), h₂.eventually (eventually_head hx),
    (continuous_fst.tendsto (s, (0 : ℝ))).eventually (Ioi_mem_nhds hs)] with z hz₁ hz₂ hz ht
  exact continuous_reading hr hz ht hz₁ hz₂ he l Δ B

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
