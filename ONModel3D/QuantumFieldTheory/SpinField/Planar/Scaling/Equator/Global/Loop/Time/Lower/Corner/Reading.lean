module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Fixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the physical angular row from two signed corner readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Corner

open Set Filter MeasureTheory StatisticalMechanics
open Light (Index Patch)
open Light.Plane (family)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s : ℕ}

open UniqueCFT.Entropy
open Recovery.Plane.Sheet.Mirror (OnSide)
open Light.Plane (rowOn)
open Crossing (R₀ R_nat wholeSample)
open Symmetry (Flip)

variable {i : ℕ} {m n u v : ℤ} {C E K J p η a b d h γ M : ℝ}
    {ξ ζ : sections (family ν)}

def ticks (t : ℕ → ℝ) (i : ℕ) := ⌊Real.exp (t i)/2⌋₊+1

theorem ticks_eq (t : ℕ → ℝ) (i : ℕ) : (ticks t i:ℝ) = R₀ t i := (R_nat t (i,0,0)).symm

theorem ticks_limit (ht : Tendsto t U atTop) : Tendsto (ticks t) U atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  simp only [ticks_eq]
  exact tendsto_atTop_mono (fun i => (Crossing.speed_lt_R t (i,0,0)).le)
    ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two)

include hW in
theorem reading (hfull : Full hν p η) (hη : 0 < η)
    (hm : m ≤ n) (hn : 2*a*R₀ t i ≤ ((n-m).toNat:ℝ))
    (hu : u ≤ v) (hv : 2*b*R₀ t i ≤ ((v-u).toNat:ℝ))
    (hrec : RecoveryOn a b d p η h γ M (ticks t i))
    (hC : 0 < C) (hE : 0 < E) (hK : 0 < K) (hJ : 0 < J)
    (hx : Both hν m u ((C:ℂ)⁻¹ • ξ.val i)) (hy : Both hν m u ((E:ℂ)⁻¹ • ζ.val i))
    {B D : Finset Sweep.Site} (hX : rowOn W X i B) (hY : rowOn W Y i D)
    (hx' : ∀ p, ‖X.val p‖ ≤ K) (hy' : ∀ p, ‖Y.val p‖ ≤ J)
    (hB : OnSide 0 true n B) (hD : OnSide 0 false m D)
    (hB' : OnSide 0 true v (B.map Flip.swap.site.toEmbedding))
    (hD' : OnSide 0 false u (D.map Flip.swap.site.toEmbedding)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.re| ≤ h → |z.im| ≤ d → ‖f z‖ ≤ C*E*K*J) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊h*R₀ t i⌋₊ →
        ‖f ((j:ℂ)/(R₀ t i:ℂ)) - wholeSample hν t W X Y ξ ζ 1 i j‖ ≤
          (C*E*K*J*M+1)*Real.exp (-γ*R₀ t i) := by
  rw [← ticks_eq] at hn hv ⊢
  obtain ⟨T,S,hT,hS,he⟩ := Crossing.truncate_samples hν hW hX hY hx' hy' (ξ.val i) (ζ.val i)
    ⌊h*(ticks t i:ℝ)⌋₊ (ticks t i) (Real.exp_pos (-γ*(ticks t i:ℝ)))
  have hp : 0 < ticks t i := Nat.succ_pos _
  obtain ⟨f,hf,hb,hf'⟩ := normalized hν hfull hη hp hm hn hu hv hrec hx hy hT hS hK hJ
    hB hD hB' hD'
  have hnorm : ‖((C*E*K*J:ℝ):ℂ)‖ = C*E*K*J := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < C*E*K*J)]
  refine ⟨fun z => ((C*E*K*J:ℝ):ℂ)*f z,hf.const_mul _,fun z hz hw => ?_,fun j hj hl => ?_⟩
  · dsimp only
    rw [norm_mul,hnorm]
    exact mul_le_of_le_one_right (by positivity) (hb z hz hw)
  have hs := Axial.scaled (Light.Plane.step hν) T S (ξ.val i) (ζ.val i)
    (ticks t i) j hC hE hK hJ
  dsimp only
  rw [Complex.ofReal_natCast,wholeSample,one_mul,add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (he j hl))
  rw [← hs,← mul_sub,norm_mul,hnorm,mul_assoc (C*E*K*J)]
  exact mul_le_mul_of_nonneg_left (hf' j hj hl) (by positivity)

end Corner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
