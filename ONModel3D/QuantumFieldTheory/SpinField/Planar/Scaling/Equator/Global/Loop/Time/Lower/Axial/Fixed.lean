module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Axial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Offset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact common analytic interpolant for the two orders of fixed angular readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Axial

open Set Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Light.Plane (Whole step forward)
open Light.Frequency (displacedSample)
open Recovery.Plane
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (Tested)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {m n : ℤ} {L M : ℕ} {x y : Whole ν} {P Q : Whole ν →L[ℂ] Whole ν}

open UniqueCFT.Entropy
open scoped ComplexConjugate

private theorem scaled {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A P Q : H →L[ℂ] H) (x y : H) (L : ℕ) (j : ℤ)
    {C E K J : ℝ} (hC : 0 < C) (hE : 0 < E) (hK : 0 < K) (hJ : 0 < J) :
    (((C*E*K*J:ℝ):ℂ) *
      displacedSample A ((K:ℂ)⁻¹ • P) ((J:ℂ)⁻¹ • Q)
        ((C:ℂ)⁻¹ • x) ((E:ℂ)⁻¹ • y) L j) = displacedSample A P Q x y L j := by
  have hc : (C:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have he : (E:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne'
  have hk : (K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  have hj : (J:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ.ne'
  unfold displacedSample
  split <;> simp only [mul_apply_eq_comp,smul_apply,map_smul,inner_smul_left,inner_smul_right,
    map_inv₀,Complex.conj_ofReal,Complex.ofReal_mul] <;> field_simp

variable {C E K J R d : ℝ}

theorem fixed (hmn : m ≤ n) (hR : 0 < R) (hd : 0 < d)
    (hg : 10000000*d*R ≤ ((n-m).toNat : ℝ)) (hL : d*R < (L:ℝ))
    (hC : 0 < C) (hE : 0 < E) (hK : 0 < K) (hJ : 0 < J)
    (hx : Word.Prepared hν false (0:Fin 2).succ m ((C:ℂ)⁻¹ • x))
    (hy : Word.Prepared hν false (0:Fin 2).succ m ((E:ℂ)⁻¹ • y))
    {B D : Finset Sweep.Site} (hp : Light.Edge.Fixed hν B K P)
    (hq : Light.Edge.Fixed hν D J Q) (hB : OnSide 0 true n B) (hD : OnSide 0 false m D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ Crossing.box (-d) d d, ‖f z‖ ≤ C*E*K*J*2) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊d*R⌋₊ →
        f (((j:ℝ)*R⁻¹:ℝ):ℂ) = displacedSample (step hν) P Q x y L j := by
  have hLR : 0 < (L:ℝ) := (mul_pos hd hR).trans hL
  have hl : 0 < L := by exact_mod_cast hLR
  have h₀ : (0:Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  obtain ⟨v,w,hv,hw,he⟩ := gram hν hmn ⌊d*R⌋₊ hl hx hy
    (Assembly.tested_fixed hν hp hK true h₀ n hB) (Assembly.tested_fixed hν hq hJ false h₀ m hD)
  obtain ⟨f,hf,hb,hf'⟩ := window hν hR hd hg hv hw
  refine ⟨fun z => ((C*E*K*J:ℝ):ℂ) * f z,hf.const_mul _,?_,?_⟩
  · intro z hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < C*E*K*J)]
    exact mul_le_mul_of_nonneg_left (hb z hz) (by positivity)
  intro j hj hM
  have h' : j.natAbs < L := by
    have hh := ((Nat.cast_le.mpr hM).trans (Nat.floor_le (mul_pos hd hR).le)).trans_lt hL
    exact_mod_cast hh
  dsimp only
  rw [hf' j hM,← he j hj h' hM]
  exact scaled _ _ _ _ _ _ _ hC hE hK hJ

end Axial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
