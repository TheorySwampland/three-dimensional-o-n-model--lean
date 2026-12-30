module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Mirror

/-! The radial image of the real physical fiber splits into a
magnetic image and an error of order s to the power q. Passing
from the sphere to a plane at height t preserves the estimate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Thermal.Dose.Transport.Physical (Stage Heated Geometric unitRadial radial
  fiber value value_onto value_injective value_smul value_norm value_real value_add
  value_heat value_magnetic value_lift)
open Thermal.Dose.Transport.Physical.Invariant (Model stabilizer_rigid)
open Equator.Peak.Wall.Width (output output_le)
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped InnerProductSpace

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {Ω : H} {P : Set H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {j : E →ₗᵢ[ℂ] H} {s q : ℝ}
    (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m)
    (B : Model M D Ω J (unitRadial J l p) m j)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

include S B in
theorem magnetic_output {x : H} (hx : m x = x) (t : ℝ) : output J l p t x ∈ Set.range j := by
  apply (B.range _).mp
  apply (B.invariant _).mp
  intro u
  obtain ⟨hl,hp⟩ := stabilizer_rigid S B.magnetic u
  rw [output,hl,J.push_apply,← B.mirror,hp _ zero_le_one,← B.mirror,
    (B.invariant _).mpr hx u]

private theorem magnetic_closed (Y : Threshold.Fiber) : IsClosed (Y.magnetic : Set Y.E) := by
  have he : (Y.magnetic : Set Y.E) = ⋂ χ, {x | Y.project χ x = 0} := by
    ext x
    rw [Set.mem_iInter]
    exact Y.mem_magnetic
  rw [he]
  exact isClosed_iInter fun χ => isClosed_eq (Y.project χ).continuous continuous_const

include S g in
theorem radial_decay (hq : ∀ d ∈ (F).bottoms, q ≤ d)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (x : (F).E) (hx : x ∈ (F).magneticᗮ) :
    ‖radial J l p s (V x)‖ ≤ s^q * ‖x‖ := by
  have hr := h.real_keeps (A := radial J l p s) (fun _ hy => S.radial_keeps g hs hy)
  let A := Thermal.Dose.Transport.Physical.lift h I hI (radial J l p s) hr
  have he (d : ℝ) (w) (hw : w ∈ Threshold.level (F).heat d) : A w = s^d • w := by
    apply value_injective h I hI
    have he' : unitRadial J l p (V w) = Real.exp (-d) • V w := by
      have he₀ : (F).heat w = Real.exp (-d) • w := Module.End.mem_eigenspace_iff.mp hw
      rw [← value_heat,he₀,value_smul,Complex.coe_smul]
    rw [show V (A w) = radial J l p s (V w) from value_lift h I hI _ hr w,
      S.heats.radial_power he' hs,value_smul,Complex.coe_smul]
  have hd (d : ℝ) (hd : q ≤ d) : |s^d| ≤ s^q := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hd
  rw [← value_lift h I hI _ hr x,value_norm]
  exact off_magnetic (Thermal.Dose.Transport.Physical.regular S h I hI) hq
    (Real.rpow_nonneg hs.1.le q) A (fun d => s^d) he hd hx

include S g B in
theorem output_decay (hq : ∀ d ∈ (F).bottoms, q ≤ d)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (x : (F).E) (t : ℝ) :
    ∃ z : E, ‖output J l p t (radial J l p s (V x)) - j z‖ ≤ s^q * ‖x‖ := by
  let L := (F).magnetic
  let : CompleteSpace L := (magnetic_closed F).completeSpace_coe
  let y := L.starProjection x
  have hy : m (V y) = V y := (value_magnetic h I hI _).mp (L.starProjection_apply_mem x)
  have hmy : m (radial J l p s (V y)) = radial J l p s (V y) := by
    have hc := DFunLike.congr_fun (h.commute_radial S h.commute hs).eq (V y)
    change m (radial J l p s (V y)) = radial J l p s (m (V y)) at hc
    rwa [hy] at hc
  obtain ⟨z,hz⟩ := magnetic_output S B hmy t
  let w := Lᗮ.starProjection x
  have hx : V y + V w = V x := (value_add h I hI y w).symm.trans
    (congrArg V (L.starProjection_add_starProjection_orthogonal x))
  refine ⟨z,?_⟩
  rw [hz,output,output,← map_sub,← map_sub,← map_sub,← hx,add_sub_cancel_left]
  exact (output_le S.heats t _).trans ((radial_decay S g h I hI hq hs w
    (Lᗮ.starProjection_apply_mem x)).trans (mul_le_mul_of_nonneg_left
      (Lᗮ.norm_starProjection_apply_le x) (Real.rpow_nonneg hs.1.le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
