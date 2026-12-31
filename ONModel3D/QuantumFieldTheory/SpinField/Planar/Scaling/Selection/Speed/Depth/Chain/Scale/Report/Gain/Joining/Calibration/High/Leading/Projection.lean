module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay

/-! A common low relation on the inner states gives a uniform decaying
combination at each fixed exterior word. The initial delay can vary
with the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Critical Finset Filter Stress
open Critical.Interaction (Kernel)
open Spherical (Hall Data)
open Stress.Insertion.Radial (flow UnitRadius)
open Stress.Multiple.Expansion (orthogonal_decay)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {δ p : ℝ} {B : Spacing}
    {Ω : Type} {R : Ω → ℕ → Fin 4 → ℝ}

def Placed (K : Kernel 2) (δ : ℝ) (B : Spacing) (R : Ω → ℕ → Fin 4 → ℝ) : Prop :=
  ∃ y : Fin 4 → Hall K δ, ∀ O,
    ∃ (k : ℕ) (z : ℕ → Hall K δ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n in atTop,
      ‖z n‖ ≤ C ∧ ∀ i, R O (n+k) i =
        ⟪z n,flow (magneticExtension K) δ ((B.val⁻¹)^n) (y i)⟫

theorem ratio (B : Spacing) (p : ℝ) (n k : ℕ) :
    (B.val^p)^(n+k) * ((B.val⁻¹)^n)^p = (B.val^p)^k := by
  have hh := B.property
  rw [← Real.rpow_natCast_mul (inv_pos.mpr hh).le,
    mul_comm ((n:ℝ)),Real.rpow_mul_natCast (inv_pos.mpr hh).le,Real.inv_rpow hh.le,
    inv_pow,pow_add,mul_comm _ ((B.val^p)^k),mul_assoc,
    mul_inv_cancel₀ (pow_pos (Real.rpow_pos_of_pos hh p) n).ne',mul_one]

theorem kill (s : Data Q K δ) (hb : 1 < B.val) (hp : 0 ≤ p)
    [FiniteDimensional ℝ (Stress.Insertion.Radial.Band (magneticExtension K) δ p)] (hd : Module.finrank ℝ (Stress.Insertion.Radial.Band (magneticExtension K) δ p) ≤ 3)
    (h : Placed K δ B R) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ ∀ O, Limited (B.val^p) (fun n => ∑ i, c i * R O n i) := by
  obtain ⟨y,hy⟩ := h
  let V := Stress.Insertion.Radial.Band (magneticExtension K) δ p
  obtain ⟨c,hc,he⟩ := relation hd (fun i => V.orthogonalProjectionOnto (y i))
  let x := ∑ i, c i • y i
  have h₀ : V.starProjection x = 0 := by
    change V.subtypeL (V.orthogonalProjectionOnto (∑ i, c i • y i)) = 0
    rw [map_sum]
    simp only [map_smul,he,map_zero]
  have hx : x ∈ Vᗮ := by simpa only [h₀,sub_zero] using V.sub_starProjection_mem_orthogonal x
  refine ⟨c,hc,fun O => ?_⟩
  obtain ⟨k,z,C,hC,hz⟩ := hy O
  have ha := Real.rpow_pos_of_pos B.property p
  refine ⟨(B.val^p)^k * C * ‖x‖,?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 hz
  filter_upwards [eventually_ge_atTop (m+k)] with j hj
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ j by omega)
  obtain ⟨hn,hr⟩ := hm n (by omega)
  have ht : UnitRadius ((B.val⁻¹)^n) := ⟨pow_pos (inv_pos.mpr B.property) n,
    pow_le_one₀ (inv_nonneg.mpr B.property.le) (inv_le_one_of_one_le₀ hb.le)⟩
  have hv := orthogonal_decay s.conformal s.bounded hp ht hx
  have hw : ∑ i, c i * R O (n+k) i =
      ⟪z n,flow (magneticExtension K) δ ((B.val⁻¹)^n) x⟫ := by
    simp only [hr,x,map_sum,map_smul,inner_sum,real_inner_smul_right]
  rw [hw,abs_mul,abs_of_pos (pow_pos ha _)]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hn hv (norm_nonneg _) hC)) (pow_pos ha _).le).trans_eq ?_
  rw [← ratio B p n k]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
