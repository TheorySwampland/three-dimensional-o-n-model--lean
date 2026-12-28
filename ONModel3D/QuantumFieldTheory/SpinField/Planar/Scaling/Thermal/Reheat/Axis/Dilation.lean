module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point

/-! Dilation of an arbitrary separated magnetic kernel in the
physical two-point unit. The two moving tables occupy literally
the same lattice sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory QFTInfra.Foundation
open Length (Band)
open Stress (position)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {η c C Δ : ℝ} {n : ℕ}
    {a z : ℕ → Spacing} {b : ℕ → Band} {x : Config 2 n}

theorem rescale (h : Realization S b a z P) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hp : ∀ r > (0:ℝ), profile P r = r ^ (-2*Δ))
    (s : ℝ) :
    let r := Real.exp s
    let hr := Real.exp_pos s
    Realization S b (zoomMesh r hr ∘ a) (multiplier r hr Δ ∘ z) (action s P) := by
  let r := Real.exp s
  have hr := Real.exp_pos s
  have hv : 0 < profile P r := by rw [hp _ hr]; positivity
  have hu : (fun j => zoomUnit (z j) hv) = multiplier r hr Δ ∘ z := by
    funext j
    apply Subtype.ext
    change (Real.sqrt (profile P r))⁻¹ * _ = r ^ Δ * _
    rw [hp _ hr,Real.sqrt_eq_rpow,← Real.rpow_mul hr.le,← Real.rpow_neg hr.le]
    congr 2
    ring
  have he := h.dilate hS hg hη hc hr hv
  rw [hu] at he
  exact he

theorem moving (h : Realization S b a z P) (hS : IsRawField S) {r : ℝ} (hr : 0 < r)
    (h' : Realization S b (zoomMesh r hr ∘ a) (multiplier r hr Δ ∘ z) Q)
    (l : Fin n → Fin 2) (hx : Function.Injective x) :
    Equator.Magnetic.kernel Q n l x =
      (r ^ Δ)^n * Equator.Magnetic.kernel P n l (r • x) := by
  let y (i : ℕ) := Collision.cell (zoomMesh r hr (a i)) ∘ x
  have ht : Tendsto (fun i => position (zoomMesh r hr (a i)) ∘ y i) atTop (𝓝 x) :=
    Equator.Magnetic.rounded_limit (zoomMesh_vanishing h.fine hr) tendsto_const_nhds
  have hu : Tendsto (fun i => position (a i) ∘ y i) atTop (𝓝 (r • x)) := by
    refine (ht.const_smul r).congr fun i => ?_
    funext j k
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,position,zoomMesh,Dilation.mesh]
    field_simp
  have hi : Function.Injective (r • x) :=
    fun _ _ he => hx (smul_right_injective _ hr.ne' he)
  have h₁ := h'.moving hS l hx (x := y) ht
  have h₂ := h.moving hS l hi hu
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.const_mul ((r ^ Δ)^n)) ?_
  exact Eventually.of_forall fun i => by simp only [Function.comp_apply,multiplier,mul_pow,mul_assoc]

theorem fixed_entry (h : Realization S b a z P) (hS : IsRawField S) {r : ℝ} (hr : 0 < r)
    (h' : Realization S b (zoomMesh r hr ∘ a) (multiplier r hr Δ ∘ z) Q)
    (l : Fin n → Fin 2) (hx : Function.Injective x)
    (he : Equator.Magnetic.kernel P n l (r • x) =
      r ^ (-(n:ℝ) * Δ) * Equator.Magnetic.kernel P n l x) :
    Equator.Magnetic.kernel P n l x = Equator.Magnetic.kernel Q n l x := by
  rw [moving h hS hr h' l hx,he,← mul_assoc,← Real.rpow_mul_natCast hr.le,
    ← Real.rpow_add hr,show Δ * n + -(n:ℝ)*Δ = 0 by ring,Real.rpow_zero,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
