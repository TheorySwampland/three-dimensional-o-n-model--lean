module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.ResponseMode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Eigen

/-! Subtracting the magnetic derivative kills the inhomogeneous term of
the translation charge. The residual is a primary vector of dimension Δ+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Critical.Interaction.Kernel 2}
    {Δ : ℝ} {n : ℕ} {x : Config 2 n}

theorem rotation_normalized (hl : Leading G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hc : UnitControl G)
    (ht : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    {m k : ℕ} (l : Fin m → Fin 2) {y : Config 2 m} (hy : Apart k y)
    (i : Fin m) (a b : Fin 3) : rotation G l i a b k y = 0 := by
  have h := ((affine_normalized hl hg hc ht hk l i a b).point y hy.injective).sub
    ((affine_normalized hl hg hc ht hk l i b a).point y hy.injective)
  simp only [eq_comm (a := b) (b := a), sub_self] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_ge_atTop k] with j hj
  exact rotation_eq hg hy hj l i a b

theorem magnet_zero (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (i : Fin 2) (l : Fin n → Fin 2) (hx : Good x) (Δ : ℝ) :
    magnet G Δ i l 0 x = radialFactor Δ x *
      K (n+1) (Fin.cons i l) (Fin.cons 0 (inversion ∘ x)) := by
  have h := hG _ (Fin.cons i l) _ (single_distinct (u := 0) (by simp [radius]) hx)
  rw [Fin.comp_cons] at h
  exact congrArg (radialFactor Δ x * ·) h

theorem charge_primary (hl : Leading G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hc : UnitControl G)
    (ht : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (i : Fin 2) (l : Fin n → Fin 2) (hx : Good x) (b j : Fin 3) :
    ⟪chargeState hg i b, P G Δ l x j⟫_ℝ =
      if b = j then 2 * Δ * magnet G Δ i l 0 x else 0 := by
  have hy := single_distinct (u := 0) (by simp [radius]) hx
  obtain ⟨k, hak, h₄⟩ := ((apart_at hy).and (eventually_ge_atTop 4)).exists
  rw [charge_response hg i l hx, interior_rotation hg hx i l h₄ hak,
    interior_dilation hg hx i l h₄ hak, rotation_normalized hl hg hc ht hk _ hak,
    dilation_normalized hl hg hc ht hk _ hak, magnet_zero hG i l hx]
  split
  · ring_nf
    rfl
  ring

theorem gradient_primary (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j : Fin 3) :
    ⟪magneticGradient hg i b, P G Δ l x j⟫_ℝ =
      if b = j then 2 * Δ * magnet G Δ i l 0 x else 0 := by
  rw [P, magneticGradient_derivative hg i b l hx]
  exact magnet_translation hg hx i l b j

theorem weak_residual (hl : Leading G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hc : UnitControl G)
    (ht : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (i : Fin 2) : WeakVector G Δ (Δ + 1) (residualState hg i) where
  dilation _ l _ hx b := residual_dilation hg i l hx b
  primary _ l _ hx b j := by
    rw [residualState, inner_sub_left, charge_primary hl hg hc ht hk hG i l hx b j,
      gradient_primary hg i l hx b j, sub_self]
  rotation _ l _ hx b j k := residual_rotation hg i l hx b j k

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
