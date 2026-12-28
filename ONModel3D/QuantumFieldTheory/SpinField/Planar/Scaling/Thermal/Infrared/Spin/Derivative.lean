module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin.Gram

/-! Differentiating angular readings against translations gives the
transformation of the three lowered vectors. All derivatives are taken
on finite configurations away from the collision set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open Stress.Insertion
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l : ℝ} {i j : Fin 3}
    {x y : Space G Δ}
    {v : Space G Δ} {n : ℕ} {z : Config 2 n}

def Speed (x v : Space G Δ) : Prop :=
  ∀ w : Word, ⟪v,vector G Δ w⟫_ℝ = ⟪x,Word.M G Δ 0 1 w⟫_ℝ

structure Frequency (l : ℝ) (x y : Space G Δ) : Prop where
  first : Speed x (l • y)
  second : Speed y ((-l) • x)

theorem Speed.read (h : Speed x v) (r : Fin n → Fin 2) (hz : Good z) :
    ⟪v,Radial.state G Δ r z⟫_ℝ = ⟪x,Radial.M G Δ r z 0 1⟫_ℝ := by
  have he := h (hz.word r)
  rw [vector_eq_state] at he
  exact he

theorem Speed.velocity (h : Speed x v) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hx : x ∈ Band G Δ p) :
    -angularVelocity G Δ 0 1 x = v := by
  apply inner_vector_ext
  intro w
  have he := velocity_tangent hc hb (transverse_bound hc hb)
    (by decide : (0:Fin 3) ≠ 1) hx (raw w)
  rw [lift_raw,M₀,lin_raw] at he
  rw [inner_neg_left,he,neg_neg,h w]

theorem Frequency.primary (h : Frequency l x y) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hp : p < l+1) (hl : 1 ≤ l)
    (hx : x ∈ Band G Δ p) (hy : y ∈ Band G Δ p) (hu : Lowest x) (hv : Lowest y) :
    x = 0 ∧ y = 0 :=
  primary_zero hc hb hp hl ⟨hx,hu⟩ ⟨hy,hv⟩
    (h.first.velocity hc hb hx) (h.second.velocity hc hb hy)

theorem lowered_state (h : Lowers i x y) (r : Fin n → Fin 2) (hz : Good z) :
    ⟪y,state G Δ r z⟫_ℝ = ⟪x,Radial.P G Δ r z i⟫_ℝ := by
  have he := h.vector (hz.word r)
  rw [vector_eq_state] at he
  exact he

theorem Speed.lower (h : Speed x v) (hc : G.IsConformal (fun _ => Δ)) (hi : Lowers i x y)
    (r : Fin n → Fin 2) (hz : Good z) :
    ⟪y,Radial.M G Δ r z 0 1⟫_ℝ = ⟪v,Radial.P G Δ r z i⟫_ℝ -
      ⟪x,fderiv ℝ (state G Δ r) z (Radial.angular (translation n i) 0 1)⟫_ℝ := by
  let w := Radial.angular z 0 1
  let d := translation n i
  have ht (a : Config 2 n) : ∀ᶠ s in 𝓝 (0:ℝ), Good (z + s • a) := by
    have hl : Tendsto (fun s : ℝ => z + s • a) (𝓝 0) (𝓝 z) := by
      simpa using (ray_deriv z a).continuousAt.tendsto
    exact hl.eventually hz.eventually
  have h₁ := (hasDerivAt_const (0:ℝ) y).inner ℝ
    (through (state_deriv hc r hz).differentiableAt w)
  have h₂ := (hasDerivAt_const (0:ℝ) x).inner ℝ (P_deriv hc r hz w i)
  have h₃ := (hasDerivAt_const (0:ℝ) v).inner ℝ
    (through (state_deriv hc r hz).differentiableAt d)
  have h₄ := (hasDerivAt_const (0:ℝ) x).inner ℝ (angular_deriv hc r hz d 0 1)
  rw [inner_zero_left,add_zero] at h₁ h₂ h₃ h₄
  have hs := h₁.unique (h₂.congr_of_eventuallyEq
    ((ht w).mono fun _ h' => lowered_state hi r h'))
  have hh := h₃.unique (h₄.congr_of_eventuallyEq
    ((ht d).mono fun _ h' => h.read r h'))
  rw [inner_add_right,(state_smooth hc r hz).isSymmSndFDerivAt (by simp) d w] at hh
  exact hs.trans (eq_sub_of_add_eq hh.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin
end
