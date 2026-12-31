module

public import ONModel3D.StatisticalMechanics.Cylinder.Origin.Selection
public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Origin
import Mathlib.Tactic

/-! At zero frequency the transverse Ward identity turns the Riccati
residual into a first derivative of the magnetization. The two factors
of the field conversion cancel four powers of the width. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin

open Filter
open Shape (widths width_pos magnetic spectrum scaleField)
open Excess (lower upper)
open scoped Topology

variable {N L : ℕ+} {β ρ m δ t d C : ℝ} {r : ℕ} [NeZero r] {i : Fin N}

private theorem product (hρ : 0 < ρ) (hm : 0 < m) (ht : 0 < t) (hi : i ≠ 0)
    (hq : HasDerivAt (fun u => spectrum N L β ρ m r u i 0) (scaleField L ρ m * d) t) :
    DifferentiableAt ℝ (magnetic N L β ρ m r) t ∧
    magnetic N L β ρ m r t * deriv (magnetic N L β ρ m r) t =
      scaleField L ρ m ^ 2 * t *
        (magnetic N L β ρ m r t * d + spectrum N L β ρ m r t i 0 ^ 2) := by
  have he : magnetic N L β ρ m r =ᶠ[𝓝 t]
      fun u => Shape.field L ρ m u * spectrum N L β ρ m r u i 0 := by
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [Shape.spectrum_zero L β hρ hm r hu hi,mul_div_cancel₀ _ (Shape.field_pos L hρ hm hu).ne']
  have hd := ((Shape.field_deriv L ρ m t).fun_mul hq).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,he.eq_of_nhds,Shape.field_eq]
  ring

private theorem conversion (L : ℕ+) (hm : 0 < m) (ρ t C : ℝ) :
    scaleField L ρ m ^ 2 * t * (C * (L.val:ℝ)^(4 - 1/100:ℝ)) =
      (m/2) * ((2*C*ρ^2/m^3) * t * (L.val:ℝ)^(-(1/100):ℝ)) := by
  have hL := width_pos L
  rw [scaleField,sub_eq_add_neg,Real.rpow_add hL,Real.rpow_ofNat]
  field_simp

theorem slope (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ < 1)
    (hr : Connected.Riccati N β ρ (spontaneousMagnetization N β) r δ) :
    ∃ K > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      DifferentiableAt ℝ (magnetic N L β ρ (spontaneousMagnetization N β) r) t ∧
      |deriv (magnetic N L β ρ (spontaneousMagnetization N β) r) t| ≤
        K * t * (L.val:ℝ)^(-(1/100):ℝ) := by
  let i : Fin N := ⟨1,hN⟩
  have hi : i ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp [i])
  obtain ⟨C,hC,h⟩ := hr
  refine ⟨2*C*ρ^2/(spontaneousMagnetization N β)^3,by positivity,?_⟩
  filter_upwards [h,positive hN hβ hm hρ r hδ hd] with L hL hp t ht
  obtain ⟨d,hder,hbound⟩ := hL t ht i 0 (Shape.fundamental_zero L r)
  have ht' := (Excess.lower_pos δ L).trans_le ht.1
  have hu := hp t ht
  obtain ⟨hf,he⟩ := product hρ hm ht' hi hder
  have h₁ : 0 ≤ scaleField L ρ (spontaneousMagnetization N β) ^ 2 * t :=
    mul_nonneg (sq_nonneg _) ht'.le
  have ha := congrArg abs he
  rw [abs_mul,abs_of_pos ((half_pos hm).trans_le hu),abs_mul,abs_of_nonneg h₁] at ha
  refine ⟨hf,le_of_mul_le_mul_left ?_ (half_pos hm)⟩
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (ha.trans_le ?_)
  exact (mul_le_mul_of_nonneg_left hbound h₁).trans_eq (conversion L hm ρ t C)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin
