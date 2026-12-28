module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Pair

/-! After dividing by the pair covariance a colliding opposite pair
leaves exactly the old reading. The finitely many replacement words
stay separated at the limiting configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {n : ℕ} {Δ : ℝ} {X : Config 2 n} {x : Point 2}

theorem continuous_reading (h : Realization S b a z P) (hS : IsRawField S)
    (s : Fin n → Bool) (hi : Function.Injective X) : ContinuousAt (reading P s) X := by
  obtain ⟨_,_,hr⟩ := h.reconstructs hS
  obtain ⟨_,hk,ha⟩ := FirstZero.Ball.exists_analytic hr
  have ho := Equator.Magnetic.analytic hr.1 hk ha
  exact tendsto_finsetSum Finset.univ fun l _ =>
    (ho _ l X hi).continuousAt.tendsto.const_mul (Heat.Sign.coefficient s l)

private theorem tendsto_error (h : Realization S b a z P) (hS : IsRawField S)
    (Δ : ℝ) (s : Fin n → Bool) (hi : Function.Injective X)
    (hx : ∀ i, x ≠ X i) {ι : Type*} {L : Filter ι} {u v : ι → Point 2}
    (hu : Tendsto u L (𝓝 x)) (hv : Tendsto v L (𝓝 x)) :
    Tendsto (fun j => error P Δ s X (u j) (v j)) L (𝓝 (error P Δ s X x x)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  have ht := (tendsto_const_nhds (x := X)).update i hv
  have hp : Tendsto (fun j => powerKernel Δ (u j) (X i)) L (𝓝 (powerKernel Δ x (X i))) :=
    ((radius_continuous.tendsto _).comp (hu.sub_const (X i))).rpow_const
      (.inl (radius_pos (sub_ne_zero.mpr (hx i))).ne')
  exact ((continuous_reading h hS s (changed hi hx i)).tendsto.comp ht).mul hp

theorem collapse (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (hΔ : 0 < Δ) (s : Fin n → Bool)
    (hi : Function.Injective X) (hx : ∀ i, x ≠ X i) :
    Tendsto (fun y => reading P (Heat.Sign.append true s) (insert X x y) /
      powerKernel Δ x y) (𝓝[≠] x) (𝓝 (reading P s X)) := by
  have ht : Tendsto (fun y => y) (𝓝[≠] x) (𝓝 x) := nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : Point 2 => x) (𝓝[≠] x) (𝓝 x) := tendsto_const_nhds
  have hp : Tendsto (fun y => (powerKernel Δ x y)⁻¹) (𝓝[≠] x) (𝓝 0) := by
    have hv : Tendsto (fun y => y-x) (𝓝[≠] x) (𝓝 0) := by simpa using ht.sub_const x
    simpa only [powerKernel, zero_sub, neg_sub] using Collision.Pole.tendsto_inv_origin hΔ hv
  have hR := tendsto_const_nhds (f := 𝓝[≠] x) (x := reading P s X)
  have hl := hR.sub ((tendsto_error h hS Δ s hi hx ht hc).mul hp)
  have hu := hR.add ((tendsto_error h hS Δ s hi hx hc ht).mul hp)
  rw [mul_zero, sub_zero] at hl
  rw [mul_zero, add_zero] at hu
  have hd : ∀ᶠ y in 𝓝[≠] x, x ≠ y ∧ ∀ i, y ≠ X i := by
    filter_upwards [self_mem_nhdsWithin, eventually_all.mpr fun i => ht.eventually_ne (hx i)]
      with y hy hxy
    exact ⟨Ne.symm hy,hxy⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hd] with y hy
    have hk := powerKernel_pos Δ hy.1
    have he := div_le_div_of_nonneg_right (sandwich h hS hs s hi hx hy.2 hy.1).1 hk.le
    rw [sub_div,mul_div_cancel_right₀ _ hk.ne',div_eq_mul_inv (error _ _ _ _ _ _)] at he
    exact he
  · filter_upwards [hd] with y hy
    have hk := powerKernel_pos Δ hy.1
    have he := div_le_div_of_nonneg_right (sandwich h hS hs s hi hx hy.2 hy.1).2 hk.le
    rw [add_div,mul_div_cancel_right₀ _ hk.ne',div_eq_mul_inv (error _ _ _ _ _ _)] at he
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join
