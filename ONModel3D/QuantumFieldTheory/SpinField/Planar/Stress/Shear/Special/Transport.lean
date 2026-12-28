module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Smooth

/-! A finite translation on the exterior coordinates acts at an inner
point by a special conformal motion. The magnetic center is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix Insertion
open scoped Topology ContDiff

namespace WardFlux
namespace Chart

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {n : ℕ} {x : Config 2 n}

open ScalarStressKernel

theorem step_good (hx : Radial.Good x) (j : Fin 3) :
    ∀ᶠ t in 𝓝 0, Radial.Good (Radial.step x j t) := by
  have h := (Radial.step_deriv x j).continuousAt.tendsto
  rw [Radial.step_zero] at h
  exact h.eventually hx.eventually

private theorem move_exterior (hy : Radial.Good (Radial.step x j t)) :
    move j t ∘ (inversion ∘ Radial.step x j t) = inversion ∘ x :=
  funext (step_move hy)

private theorem den_center (hx : Radial.Good x) (hy : Radial.Good (Radial.step x j t))
    (hd : 0 < den j t u) :
    ∀ k, 0 < den j t ((Fin.cons u (inversion ∘ Radial.step x j t) : Config 2 (n+1)) k) := by
  intro k
  cases k using Fin.cases with
  | zero => exact hd
  | succ k => exact step_den_pos hx hy k

theorem magnet_move (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (hy : Radial.Good (Radial.step x j t)) (hr : radius u < 1) (hd : 0 < den j t u)
    (i : Fin 2) (l : Fin n → Fin 2) :
    magnet G Δ i l (move j t u) x =
      den j t u ^ Δ * magnet G Δ i l u (Radial.step x j t) := by
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (.inl ∘ l)
  let y : Config 2 (n+1) := Fin.cons u (inversion ∘ Radial.step x j t)
  have ha := primary hc L (magnet_distinct hy hr) (den_center hx hy hd)
  have hl : (fun k => transform (rotor j t (y k)) (L k)) = L := by
    funext k
    cases k using Fin.cases <;> rfl
  have hw : (∏ k : Fin (n+1), den j t (y k) ^ dimension (fun _ => Δ) (L k)) =
      den j t u ^ Δ * ∏ k, den j t (inversion (Radial.step x j t k)) ^ Δ := by
    rw [Fin.prod_univ_succ]
    rfl

  rw [hl, hw, Fin.comp_cons, move_exterior hy] at ha
  change radialFactor Δ x * G (n+1) L (Fin.cons (move j t u) (inversion ∘ x)) =
    den j t u ^ Δ * (radialFactor Δ (Radial.step x j t) * G (n+1) L y)
  rw [ha, ← step_factor hx hy Δ]
  ring

def rotated (j : Fin 3) (t : ℝ) (u : Point 2) (A : Tensor) : Tensor :=
  rotor j t u * A * (rotor j t u).transpose

theorem correlator_move_of_primary (hc : G.IsPrimary (fun _ => Δ)) (hx : Radial.Good x)
    (hy : Radial.Good (Radial.step x j t)) (hu : u ≠ 0) (hr : radius u < 1)
    (hd : 0 < den j t u) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    correlator G Δ i l (rotated j t u A) (move j t u) x =
      den j t u ^ 3 * correlator G Δ i l A u (Radial.step x j t) := by
  let L (D : Tensor) : Fin (n + 2) → Fin 2 ⊕ Tensor :=
    Fin.cons (.inr D) (Fin.cons (.inl i) (.inl ∘ l))
  let y : Config 2 (n+2) := Fin.cons u (Fin.cons 0 (inversion ∘ Radial.step x j t))
  have hp : ∀ k, 0 < den j t (y k) := by
    intro k
    cases k using Fin.cases with
    | zero => exact hd
    | succ k => exact den_center hx hy (u := 0) (by simp [den_origin]) k
  have ha := primary_of_primary hc (L A) (correlator_distinct hy hu hr) hp
  have hl : (fun k => transform (rotor j t (y k)) (L A k)) = L (rotated j t u A) := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k => cases k using Fin.cases <;> rfl

  have hw : (∏ k : Fin (n+2), den j t (y k) ^ dimension (fun _ => Δ) (L A k)) =
      den j t u ^ 3 * ∏ k, den j t (inversion (Radial.step x j t k)) ^ Δ := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    change den j t u ^ ((2 : ℕ) + 1 : ℝ) *
      (den j t 0 ^ Δ * ∏ k, den j t (inversion (Radial.step x j t k)) ^ Δ) = _
    rw [den_origin, Real.one_rpow, one_mul]
    norm_num
  rw [hl, hw, Fin.comp_cons, Fin.comp_cons, move_origin, move_exterior hy] at ha
  change radialFactor Δ x *
      G (n+2) (L (rotated j t u A)) (Fin.cons (move j t u) (Fin.cons 0 (inversion ∘ x))) =
    den j t u ^ 3 * (radialFactor Δ (Radial.step x j t) * G (n+2) (L A) y)
  rw [ha, ← step_factor hx hy Δ]
  ring

theorem correlator_move (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (hy : Radial.Good (Radial.step x j t)) (hu : u ≠ 0) (hr : radius u < 1)
    (hd : 0 < den j t u) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    correlator G Δ i l (rotated j t u A) (move j t u) x =
      den j t u ^ 3 * correlator G Δ i l A u (Radial.step x j t) :=
  correlator_move_of_primary hc.primary hx hy hu hr hd i l A

end Chart
end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
