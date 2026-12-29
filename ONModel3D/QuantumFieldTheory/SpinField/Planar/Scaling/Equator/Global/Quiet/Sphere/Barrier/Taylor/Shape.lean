module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Shape.Round
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Flat

/-! One local bound controls the flat sensor, the change in the round
source and every source on the affine segment between its endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical Set Metric Real
open QFTInfra.Foundation (Point radius)

private theorem flat_base_local (Δ : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    Local R 1 (flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩) := by
  constructor
  · intro x hx
    have he : x ∉ closedBall (0:Point 2) 2 := by
      simpa [mem_closedBall,dist_zero_right] using (show 2 ≤ 2*R by linarith).trans_lt hx
    rw [flatTest_apply]
    exact image_eq_zero_of_notMem_tsupport fun hy => he
      (flatWeight_support Δ ⟨le_rfl,zero_le_one⟩ hy)
  · intro x
    rw [flatTest_apply,abs_of_nonneg (flatWeight_nonneg Δ le_rfl x),flatWeight]
    simpa using smoothTransition.le_one (1 - radius x^2)

theorem shape {Δ : ℝ} (hd : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : ℝ} (hR : 0 < R), 1 ≤ R → ∃ f₁ f₂ u₁ u₂ : RealTest,
      ∀ {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1),
        let q := roundTest Δ (s := 0) le_rfl hR
        let u := q-roundTest Δ hs.1 hR
        Expansion R (C*R^6) s (flatTest Δ hs) (flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩) f₁ f₂ ∧
        Expansion R (C*R^6) s u 0 u₁ u₂ ∧ Collision.Window u ∧
          ∀ t ∈ Icc (-1:ℝ) 0, Collision.Window (q+t • u) ∧ Local R (C*R^6) (q+t • u) := by
  obtain ⟨f₁,f₂,F,hF,hflat⟩ := flat Δ
  obtain ⟨D,hD,hround⟩ := round_shape hd
  let C := max F D
  have hC : 1 ≤ C := hD.trans (le_max_right _ _)
  refine ⟨C,hC,fun {R} hR hR₁ => ?_⟩
  obtain ⟨u₁,u₂,hu⟩ := hround hR hR₁
  refine ⟨f₁,f₂,u₁,u₂,fun {s} hs => ?_⟩
  dsimp only
  obtain ⟨hf,ha,hb⟩ := hflat hs
  obtain ⟨hw,hseg⟩ := round_segment hd hR hs.1
  have hscale : C ≤ C*R^6 := le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hR₁)
  have hF' : F ≤ C*R^6 := (le_max_left _ _).trans hscale
  have hone : 1 ≤ C*R^6 := hC.trans hscale
  have hlarge {x : Point 2} (hx : 2*R < ‖x‖) : 2 < ‖x‖ :=
    (show 2 ≤ 2*R by linarith).trans_lt hx
  refine ⟨⟨(flat_base_local Δ hR₁).mono hone,
    ⟨fun x hx => (hf x (hlarge hx)).1,fun x => (ha x).1.trans hF'⟩,
    ⟨fun x hx => (hf x (hlarge hx)).2,fun x => (ha x).2.trans hF'⟩,
    ⟨fun x hx => flat_tail Δ hs hf x (hlarge hx),fun x => (hb x).trans
      (mul_le_mul_of_nonneg_right hF' (pow_nonneg hs.1 _))⟩⟩,
    (hu hs).mono hs.1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    hw,fun t ht => ⟨(hseg t ht).1,(hseg t ht).2.mono hone⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
