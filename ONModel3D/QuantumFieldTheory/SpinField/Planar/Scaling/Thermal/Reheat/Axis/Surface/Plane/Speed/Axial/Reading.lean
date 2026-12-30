module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Whole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Fixed
import Mathlib.Tactic.Positivity

/-! A common analytic function approximates both orders of a pair of
thermal row readings with the sharp horizontal gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Recovery.Plane.Sheet.Mirror (OnSide)
open Light.Frequency (displacedSample)

open Mirror
open Ultra
open Light.Plane (rowOn)
open Lower.Crossing (R₀ R_pos R_nat)
open Surface.Plane.Speed.Crossing (wholeSample)

section

variable (β : Band)
    {m n : ℤ} {L M : ℕ} {x y : Whole β} {P Q : Whole β →L[ℂ] Whole β}

open UniqueCFT.Entropy

variable {C E K J R ε δ H g : ℝ}

theorem fixed (h : Line β ε δ) (hε : 0 < ε) (hδ : 0 < δ) (hH : (1+ε)*H ≤ g)
    (hmn : m ≤ n) (hR : 0 < R) (hg : 2*g*R ≤ ((n-m).toNat : ℝ)) (hL : 0 < L)
    (hC : 0 < C) (hE : 0 < E) (hK : 0 < K) (hJ : 0 < J)
    (hx : Word.Prepared β false (0:Fin 2).succ m ((C:ℂ)⁻¹ • x))
    (hy : Word.Prepared β false (0:Fin 2).succ m ((E:ℂ)⁻¹ • y))
    {B D : Finset Sweep.Site} (hp : Edge.Fixed β B K P)
    (hq : Edge.Fixed β D J Q) (hB : OnSide 0 true n B) (hD : OnSide 0 false m D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ C*E*K*J) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs < L →
        ‖f (((j:ℝ)*R⁻¹:ℝ):ℂ) - displacedSample (step β) P Q x y L j‖ ≤
          C*E*K*J*Real.exp (-(2*g*δ)*R) := by
  have h₀ : (0:Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  obtain ⟨F,G,hFb,hGb,hF,hG,hFr,hGr,he⟩ := axial_integral β hL hx hy
    (Assembly.tested_fixed β hp hK true h₀ n hB) (Assembly.tested_fixed β hq hJ false h₀ m hD)
  obtain ⟨F',G',hFb',hGb',hF',hG',hFr',hGr',hs⟩ :=
    Horizontal.swap β m n hF hG hFb hGb hFr hGr
  obtain ⟨v,w,hv,hw,ht⟩ := Horizontal.transfer β hmn hF' hG' hFb' hGb' hFr' hGr'
  obtain ⟨f,hf,hb,hf'⟩ := strip β h hε hδ hR hH hg hv hw
  have hn : ‖((C*E*K*J:ℝ):ℂ)‖ = C*E*K*J := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < C*E*K*J)]
  refine ⟨fun z => ((C*E*K*J:ℝ):ℂ) * f z,hf.const_mul _,?_,?_⟩
  · intro z hz
    dsimp only
    rw [norm_mul,hn]
    exact mul_le_of_le_one_right (by positivity) (hb z hz)
  intro j hj hM
  have hscale := Lower.Axial.scaled (step β) P Q x y L j hC hE hK hJ
  dsimp only
  rw [← hscale,he j hj hM,hs j,ht j,← mul_sub,norm_mul,hn]
  exact mul_le_mul_of_nonneg_left (hf' j) (by positivity)

end

variable (χ : ℕ → Band) {m n : ℤ} {C E K J ε δ H g : ℝ}
variable {t : ℕ → ℝ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {X Y : operators Light.Wave.Layer} {i : ℕ} {ξ η : sections (family χ)}

include hW in
theorem reading (h : Line (χ i) ε δ) (hε : 0 < ε) (hδ : 0 < δ) (hH : (1+ε)*H ≤ g)
    (hmn : m ≤ n) (hg : 2*g*R₀ t i ≤ ((n-m).toNat:ℝ))
    (hC : 0 < C) (hE : 0 < E) (hK : 0 < K) (hJ : 0 < J)
    (hx : Word.Prepared (χ i) false (0:Fin 2).succ m ((C:ℂ)⁻¹ • ξ.val i))
    (hy : Word.Prepared (χ i) false (0:Fin 2).succ m ((E:ℂ)⁻¹ • η.val i))
    {B D : Finset Sweep.Site} (hX : rowOn W X i B) (hY : rowOn W Y i D)
    (hx' : ∀ p, ‖X.val p‖ ≤ K) (hy' : ∀ p, ‖Y.val p‖ ≤ J)
    (hB : OnSide 0 true n B) (hD : OnSide 0 false m D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ C*E*K*J) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊(1/2)*R₀ t i⌋₊ →
        ‖f (((j:ℝ)*(R₀ t i)⁻¹:ℝ):ℂ) - wholeSample χ t W X Y ξ η 1 i j‖ ≤
          (C*E*K*J+1)*Real.exp (-(2*g*δ)*R₀ t i) := by
  let L : ℕ := ⌊Real.exp (t i)/2⌋₊+1
  have hR : 0 < R₀ t i := R_pos t _
  have hL : (1/2)*R₀ t i < (L:ℝ) := by
    have he : R₀ t i = L := R_nat t (i,0,0)
    exact (mul_lt_of_lt_one_left hR (by norm_num)).trans_eq he
  obtain ⟨T,S,hT,hS,he⟩ := Crossing.truncate_samples (χ i) hW hX hY hx' hy' (ξ.val i) (η.val i)
    ⌊(1/2)*R₀ t i⌋₊ L (Real.exp_pos (-(2*g*δ)*R₀ t i))
  obtain ⟨f,hf,hb,he'⟩ := fixed (χ i) h hε hδ hH hmn hR hg (Nat.succ_pos _ : 0 < L)
    hC hE hK hJ hx hy hT hS hB hD
  refine ⟨f,hf,hb,fun j hj hm => ?_⟩
  have h' : j.natAbs < L := by
    have hh := ((Nat.cast_le.mpr hm).trans
      (Nat.floor_le (by positivity : 0 ≤ (1/2)*R₀ t i))).trans_lt hL
    exact_mod_cast hh
  rw [wholeSample,one_mul,add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (he' j hj h') (he j hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial
end
