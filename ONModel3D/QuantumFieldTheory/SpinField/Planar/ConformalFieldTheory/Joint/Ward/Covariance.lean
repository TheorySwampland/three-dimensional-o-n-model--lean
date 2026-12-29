module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Covariance.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Magnetic

/-! # The primary variations of one word add to zero

A conformal generator is a combination of translations, one dilation,
three rotations and three special conformal motions. The total variation
is linear in the generator and vanishes on each of these families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

open Stress.WardFlux

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Config 2 n}

/-- The rotated label is linear in the infinitesimal rotation. -/
theorem rotate_linear (hG : IsPolarized G) (l : Fin n → Label) (hx : Function.Injective x)
    (i : Fin n) (m : Label) :
    IsLinearMap ℝ (fun R : Frame 2 =>
      G n (Function.update l i (CurrentStressKernel.rotate R m)) x) := by
  rcases m with (s | ⟨c, v⟩) | A
  · have h₀ := (hG.spin n l x hx i).map_zero
    have h (R : Frame 2) :
        G n (Function.update l i (CurrentStressKernel.rotate R (.inl (.inl s)))) x = 0 := h₀
    exact ⟨fun _ _ => by simp only [h, add_zero], fun _ _ => by simp only [h, smul_zero]⟩
  · have h := hG.current n l x hx i
    constructor
    · intro R S
      exact (congrArg (fun q => G n (Function.update l i (axial q)) x)
        (Matrix.add_mulVec R S v)).trans (h.map_add _ _)
    · intro r R
      exact (congrArg (fun q => G n (Function.update l i (axial q)) x)
        (Matrix.smul_mulVec r R v)).trans (h.map_smul _ _)
  · have h := hG.tensor n l x hx i
    constructor
    · intro R S
      refine (congrArg (fun q : Frame 2 => G n (Function.update l i (.inr q)) x) ?_).trans
        (h.map_add (R * A + A * R.transpose) (S * A + A * S.transpose))
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    · intro r R
      refine (congrArg (fun q : Frame 2 => G n (Function.update l i (.inr q)) x) ?_).trans
        (h.map_smul r (R * A + A * R.transpose))
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

/-- The three infinitesimal fields at the insertions. -/
abbrev Data (n : ℕ) : Type := Config 2 n × (Fin n → Frame 2) × (Fin n → ℝ)

/-- The total variation as a linear functional of the infinitesimal fields. -/
def variationMap (hG : IsPolarized G) (Δ : ℝ) (l : Fin n → Label)
    (hx : Function.Injective x) : Data n →ₗ[ℝ] ℝ where
  toFun q := variation G Δ l x q.1 q.2.1 q.2.2
  map_add' q r := by
    have h (i : Fin n) := (rotate_linear hG l hx i (l i)).map_add (q.2.1 i) (r.2.1 i)
    simp only [variation, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, h, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' c q := by
    have h (i : Fin n) := (rotate_linear hG l hx i (l i)).map_smul c (q.2.1 i)
    simp only [variation, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, h, smul_eq_mul,
      mul_left_comm _ c, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- Coordinates of a generator along the four families. -/
theorem generator_data (g : Generator 2) (x : Config 2 n) :
    ((fun i => g.velocity (x i), fun i => g.rotation (x i), fun i => g.dilation (x i)) : Data n) =
      (fun _ => g.b, fun _ => 0, fun _ => 0) + g.rate • (x, fun _ => 0, fun _ => 1) +
        (∑ j, ∑ k, (-(g.R j k) / 2) • ((fun i => (-Motion.J j k).mulVec (x i),
          fun _ => -Motion.J j k, fun _ => 0) : Data n)) +
        ∑ j, g.c j • ((fun i => specialField (x i) j, fun i => specialFrame (x i) j,
          fun i => 2 * x i j) : Data n) := by
  have hR (a b : Fin 3) : g.R b a = -g.R a b := congrFun (congrFun g.hR a) b
  have hd (a : Fin 3) : g.R a a = 0 := by linarith only [hR a a]
  have h₁ := hR 0 1
  have h₂ := hR 0 2
  have h₃ := hR 1 2
  have hs (f : Axis 2 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i a
    simp only [Prod.fst_add, Prod.smul_mk, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, Matrix.neg_mulVec, Pi.neg_apply, Motion.J_apply, Pi.sub_apply, smul_eq_mul,
      specialField, Generator.velocity, Matrix.mulVec, dotProduct, hs, axis]
    fin_cases a <;> simp [hd, h₁, h₂, h₃] <;> ring
  · funext i
    ext a b
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, Prod.fst_sum, Prod.snd_sum, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.sub_apply, Matrix.zero_apply, Motion.J, Matrix.single_apply,
      smul_eq_mul, specialFrame, Generator.rotation, Matrix.vecMulVec_apply, hs,
      axis]
    fin_cases a <;> fin_cases b <;> simp [hd, h₁, h₂, h₃] <;> ring
  · funext i
    simp only [Prod.snd_add, Prod.smul_mk, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Generator.dilation, dotProduct, hs]
    ring

/-- The primary variations of all insertions of a covariant word cancel. -/
theorem sum_response (hG : IsPolarized G)
    (hc : PrimaryCovariance G (CurrentStressKernel.dimension fun _ => Δ)
      CurrentStressKernel.transform)
    (g : Generator 2) (l : Fin n → Label) (hx : Function.Injective x) :
    ∑ i, response G Δ g l x i = 0 := by
  have h : variationMap hG Δ l hx
      (fun i => g.velocity (x i), fun i => g.rotation (x i), fun i => g.dilation (x i)) = 0 := by
    have ht := variation_translation hG hc l hx g.b
    have hd := variation_dilation hG hc l hx
    have hr := variation_rotation hG hc l hx
    have hs := variation_special hG hc l hx
    change variationMap hG Δ l hx (fun _ => g.b, fun _ => 0, fun _ => 0) = 0 at ht
    change variationMap hG Δ l hx (x, fun _ => 0, fun _ => 1) = 0 at hd
    change ∀ j k, variationMap hG Δ l hx (fun i => (-Motion.J j k).mulVec (x i),
      fun _ => -Motion.J j k, fun _ => 0) = 0 at hr
    change ∀ j, variationMap hG Δ l hx (fun i => specialField (x i) j,
      fun i => specialFrame (x i) j, fun i => 2 * x i j) = 0 at hs
    rw [generator_data]
    simp only [map_add, map_sum, map_smul, ht, hd, hr, hs, smul_zero, Finset.sum_const_zero,
      add_zero]
  change variation G Δ l x _ _ _ = 0 at h
  rw [← h, variation, Finset.sum_mul]
  have hv : (∑ i, fderiv ℝ (fun p => G n l (Function.update x i p)) (x i) (g.velocity (x i))) =
      fderiv ℝ (G n l) x fun i => g.velocity (x i) := by
    rw [← Finset.univ_sum_single (fun i => g.velocity (x i)), map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      position_derivative (hG.differentiableAt l hx) i (g.velocity (x i))
  simp only [response, Finset.sum_add_distrib, hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
