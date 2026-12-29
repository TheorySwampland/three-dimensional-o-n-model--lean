module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.WholeSample

/-! Apply the fixed interpolation to all genuine angular readings in one lattice row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Axial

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
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s : ℕ} {u : ℝ}

open UniqueCFT.Entropy
open Recovery.Plane.Sheet.Mirror
open Light.Plane (rowOn)
open Crossing (R₀ R_pos R_nat wholeSample)

variable {i : ℕ} {m n : ℤ} {C E K J d : ℝ} {ξ η : sections (family ν)}

include hW in
theorem reading (hmn : m ≤ n) (hd : 0 < d) (hd' : d < 1)
    (hg : 10000000*d*R₀ t i ≤ ((n-m).toNat:ℝ))
    (hC : 0 < C) (hE : 0 < E) (hK : 0 < K) (hJ : 0 < J)
    (hx : Word.Prepared hν false (0:Fin 2).succ m ((C:ℂ)⁻¹ • ξ.val i))
    (hy : Word.Prepared hν false (0:Fin 2).succ m ((E:ℂ)⁻¹ • η.val i))
    {B D : Finset Sweep.Site} (hX : rowOn W X i B) (hY : rowOn W Y i D)
    (hx' : ∀ p, ‖X.val p‖ ≤ K) (hy' : ∀ p, ‖Y.val p‖ ≤ J)
    (hB : OnSide 0 true n B) (hD : OnSide 0 false m D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ Crossing.box (-d) d d, ‖f z‖ ≤ C*E*K*J*2) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊d*R₀ t i⌋₊ →
        ‖f (((j:ℝ)*(R₀ t i)⁻¹:ℝ):ℂ) - wholeSample hν t W X Y ξ η 1 i j‖ ≤
          Real.exp (-R₀ t i) := by
  let L : ℕ := ⌊Real.exp (t i)/2⌋₊+1
  have hR : 0 < R₀ t i := R_pos t _
  have hL : d*R₀ t i < (L:ℝ) := by
    have he : R₀ t i = L := R_nat t (i,0,0)
    exact (mul_lt_of_lt_one_left hR hd').trans_eq he
  obtain ⟨T,S,hT,hS,he⟩ := Crossing.truncate_samples hν hW hX hY hx' hy' (ξ.val i) (η.val i)
    ⌊d*R₀ t i⌋₊ L (Real.exp_pos (-R₀ t i))
  obtain ⟨f,hf,hb,h⟩ := fixed hν hmn hR hd hg hL hC hE hK hJ hx hy hT hS hB hD
  refine ⟨f,hf,hb,fun j hj hm => ?_⟩
  rw [h j hj hm,wholeSample,one_mul]
  exact he j hm

end Axial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
