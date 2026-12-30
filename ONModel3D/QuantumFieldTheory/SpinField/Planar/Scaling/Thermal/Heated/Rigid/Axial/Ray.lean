module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Passage

/-! Prepare an external real spin after contracting a centered
antipodal dipole. A reading vanishing on the bare spin removes
the vacuum term at every positive width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}


open Dose.Neutral.Dipole (emptyWord vacuum doublet shell centered flow_centered)
open Dose.Sphere.Power (Leading)
open Buffer (mass shrink shrink_pos)

variable {s : ℝ} {r : Bond.Radial Q Δ μ}

def front (i : Fin 3) (hs : 0 < s) (hu : s < 1) (j : Fin 2) : Word :=
  Buffer.step (site_radius i) 0 (doublet (half_pos hs) (by linarith only [hu]) j)

def ray (i : Fin 3) (y : Magnetic K Δ) (e s : ℝ) :=
  ⟪y,Insert.action K Δ (site_radius i)
    ((s^e)⁻¹ • flow (magneticExtension K) Δ s (base K Δ))⟫_ℝ

theorem Data.ray_limit (D : Data r e i) (y : Magnetic r.K Δ) :
    Tendsto (ray i y e) (𝓝[>] 0)
      (𝓝 (Insert.unit Δ e * ⟪y,prepare r.K Δ e i D.ground⟫_ℝ)) := by
  have ht := (Insert.action r.K Δ (site_radius i)).continuous.continuousAt.tendsto.comp
    (Leading.limit D.profile)
  rw [prepare,real_inner_smul_right,mul_inv_cancel_left₀ (Insert.unit_pos Δ e).ne']
  exact (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ) ht

private theorem plain_word (K : Kernel 2) (Δ : ℝ) (i : Fin 3) :
    vector (magneticExtension K) Δ (Buffer.step (site_radius i) 0 emptyWord) =
      pole K Δ (site i) := by
  let w := Buffer.step (site_radius i) 0 emptyWord
  have hl : w.label = fun _ : Fin 1 => (0:Fin 2) := by funext j; fin_cases j; rfl
  have hx : w.point = fun _ : Fin 1 => site i := by funext j; fin_cases j; rfl
  rw [vector_eq_state]
  erw [hl,hx]
  rfl

theorem Data.ray_value (D : Data r e i) {y : Magnetic r.K Δ}
    (hy : ⟪y,pole r.K Δ (site i)⟫_ℝ = 0) (hs : 0 < s) (hu : s < 1) :
    ray i y e s =
      (mass Δ (site i) * shrink^e / 2) * ((shrink*s)^(2*Δ-e) *
        ∑ j, ⟪y,vector (magneticExtension r.K) Δ (front i hs hu j)⟫_ℝ) := by
  have h := D.line.geometry
  have he := Insert.action_word r h D.wick (site_radius i)
  have hv := he emptyWord
  rw [plain_word] at hv
  have ht : UnitRadius s := ⟨hs,hu.le⟩
  rw [ray,map_smul,real_inner_smul_right,base,flow_centered h ht,centered,shell,
    map_sub,map_smul,map_sum,vacuum,hv,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,hy,mul_zero,sub_zero,inner_sum]
  have h₁ (j : Fin 2) :
      Insert.action r.K Δ (site_radius i)
        (vector (magneticExtension r.K) Δ (doublet
          (mul_pos hs (by norm_num : (0:ℝ) < 1/2)) (by linarith only [hu]) j)) =
      (mass Δ (site i) * shrink^(2*Δ)) •
        vector (magneticExtension r.K) Δ (front i hs hu j) := by
    rw [he,energy_eq _ _ shrink_pos]
    change (_ * shrink^((↑(2:ℕ):ℝ)*Δ)) • _ = _
    rw [Nat.cast_ofNat]
    simp only [front,mul_one_div]
  simp only [h₁,real_inner_smul_right,← Finset.mul_sum]
  rw [show 2*(s*(1/2)) = s by ring,Real.rpow_sub (mul_pos shrink_pos hs),
    Real.mul_rpow shrink_pos.le hs.le,Real.mul_rpow shrink_pos.le hs.le]
  have hs₀ := shrink_pos
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
