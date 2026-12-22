module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Derivative

/-! Differentiating a boost at the origin annihilates each directional derivative for the energy weighted momentum marginal on a mass slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Complex (I)
variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}
variable {i : Fin 2} {r : ℝ} {y : Plane}
variable {M R : ℝ} {A : Set ℝ} {g : Plane → ℝ}

theorem boost_deriv (i : Fin 2) (q : EnergyPoint) (s : ℝ) :
    HasDerivAt (fun r => (boost i r q).2) ((boost i s q).1 • basis i) s := by
  exact ((((Real.hasDerivAt_sinh s).mul_const q.1).add
    (((Real.hasDerivAt_cosh s).sub_const 1).mul_const (q.2 i))).smul_const _).const_add _

theorem Slice.gradient (h : Slice σ M) (i : Fin 2) (c : Plane)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ y, partialAt i g (c+y) ∂plane σ) = 0 := by
  let p := fun s q => c + (boost i s q).2
  let u := fun s q => (boost i s q).1
  have hd : ∀ s q, HasDerivAt (fun r => p r q) (u s q • basis i) s :=
    fun s q => (boost_deriv i q s).const_add c
  obtain ⟨R,hR,hb⟩ := test_radius hc
  let C := M + (R + ‖c‖)
  have hm := h.nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  let U := {s | (1:ℝ)/2 ≤ Real.cosh s - |Real.sinh s|}
  have ho : U ∈ 𝓝 (0:ℝ) := by
    have hh : Continuous (fun s => Real.cosh s - |Real.sinh s|) := by fun_prop
    exact (hh.tendsto 0).eventually (le_mem_nhds
      (show (1:ℝ)/2 < Real.cosh 0 - |Real.sinh 0| by norm_num))
  have hd' := path_deriv i hg hc p u (fun _ => by unfold p; fun_prop) (by unfold u; fun_prop)
    hd ho (measurableSet_le measurable_fst measurable_const) (h.bounded (2*C)) hC
  have he : ∀ s, (∫ q, g (p s q) ∂σ) = ∫ q, g (c+q.2) ∂σ := by
    intro s
    have hi : Continuous (fun q : EnergyPoint => g (c+q.2)) :=
      hg.continuous.comp (continuous_const.add continuous_snd)
    have hh := integral_map (μ := σ) (continuous_boost i s).measurable.aemeasurable
      hi.aestronglyMeasurable
    rw [h.boost_eq] at hh
    exact hh.symm
  have hu : ∀ᵐ q ∂σ, ∀ s ∈ U, p s q ∈ tsupport g → q.1 ≤ 2*C ∧ |u s q| ≤ C := by
    filter_upwards [h.cone,h.upper] with q hq ha
    intro s hs hy
    have hn : 0 ≤ q.1 := (norm_nonneg _).trans hq
    have hl : 1/2*q.1 ≤ (boost i s q).1 := by
      apply le_trans (mul_le_mul_of_nonneg_right hs hn)
      exact energy_bound i s (fun j => (PiLp.norm_apply_le (p := 2) q.2 j).trans hq)
    have hp : ‖(boost i s q).2‖ ≤ (boost i s q).1 := by
      have hs' := invariant_sq i s q
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hq 2,norm_nonneg (boost i s q).2]
    have hu' : (boost i s q).1 ≤ C := by
      refine (energy_le hp).trans ?_
      rw [mass_boost]
      apply add_le_add ha
      have ht := (norm_sub_le (p s q) c).trans (add_le_add_left (hb _ hy) _)
      simpa [p] using ht
    exact ⟨by linarith,by rw [show u s q = (boost i s q).1 from rfl,abs_of_nonneg ((norm_nonneg _).trans hp)];exact hu'⟩
  have hz := (hd' hu).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (.of_forall he))
  rw [h.plane_integral (g := fun y => partialAt i g (c+y)) (by exact (partial_cont i hg).comp (continuous_const.add continuous_id))]
  simpa [u,p,boost] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
