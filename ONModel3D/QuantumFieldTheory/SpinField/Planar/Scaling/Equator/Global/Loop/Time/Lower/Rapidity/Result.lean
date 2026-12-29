module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Rapidity.Continuation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Rapidity.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full joint Euclidean low-energy cone on the original reflection Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

open Set Filter MeasureTheory
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)

variable {ν : Grid.Law} {t j : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : Spectrum.Layer ν 0 H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] {A B : List Spectrum.Letter} {e d : Bool} {R s : ℝ}
    (J : Spectrum.Joint L K) (hν : IsFreeBoundaryState betaChi ν) {η A₀ ε : ℝ}

private theorem close_threshold {p q b : ℝ} (hp : 0 < p) (hb : 0 ≤ b)
    (h : ∀ k : ℝ, 0 < k → k < q → p*(p*k) ≤ b) : p*(p*q) ≤ b := by
  rw [← mul_assoc,mul_comm,← le_div_iff₀ (mul_pos hp hp)]
  apply le_of_forall_lt_imp_le_of_dense
  intro k hk
  rcases le_or_gt k 0 with h₀ | h₀
  · exact h₀.trans (div_nonneg hb (mul_pos hp hp).le)
  rw [le_div_iff₀ (mul_pos hp hp),mul_comm,mul_assoc]
  exact h k h₀ hk

private theorem nonneg_real {X : Type*} [TopologicalSpace X] (D : Cone.Modes X 3 R)
    (hs : 1+3*R^(-(1/2:ℝ)) ≤ s) {a : ℝ}
    (ha : s*|(sine (a:ℂ)).im| ≤ (cosine (a:ℂ)).re) (u : X) :
    0 ≤ boosted D a u := by
  have h := (mul_nonneg (sub_nonneg.mpr ha) (D.lowP u).1).trans
    (price D hs (cosine (a:ℂ)) (sine (a:ℂ)) u)
  have hc := (coordinates (a:ℂ)).1
  have hi := (coordinates (a:ℂ)).2.2.2
  rw [hc,hi,Complex.ofReal_re,Complex.ofReal_im,Real.cos_zero,mul_one,mul_one] at h
  change 0 ≤ D.energy u * Real.cosh a - D.px u * Real.sinh a
  linarith only [h]

include hν in
/-- On a sufficiently small fixed band the spectral speed tends to one in the
Euclidean norm, including the momentum retained by each axial chart. -/
theorem vector (hη : 0 < η) (hj : J.Axial 1) (h2 : J.Axial 2) :
    ∃ (S : ℝ) (hS : 1 ≤ S), Vector (J.modes hS hj h2) η := by
  obtain ⟨ε,A,hε,hε',hA,hdir⟩ := direction hη
  obtain ⟨σ,hσ,hcont⟩ := continuation hε hε' hA
  obtain ⟨R,hR,hRσ⟩ := Sharp.cutoff hσ
  let s := 1+σ
  have hs : 1+3*R^(-(1/2:ℝ)) ≤ s := add_le_add_right hRσ _
  have hδ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) (-(1/4:ℝ))
  obtain ⟨haxis,γ,hγ,ht⟩ := hcont (s := s) (by unfold s; linarith) le_rfl hδ
  obtain ⟨S,hS,hSR,hSγ⟩ := shrink hR hγ
  refine ⟨S,hS,subband J hR hS hj h2 hSR hSγ ?_⟩
  intro u hu hq
  let D := J.modes hR hj h2
  refine hdir _ _ _ (J.energy_nonneg u) ?_
  intro a ha
  refine close_threshold (sub_pos.mpr hε') (nonneg_real D hs (haxis a ha) u) ?_
  intro k hk hk'
  obtain ⟨C,_,hc⟩ := ht hk (hk'.le.trans hq)
  refine of_decay J (screen D k) (boosted D a) (fun z => (screen_bound D k z).1) ?_
    u hu ((screen_pos D k u).mpr hk')
  intro w
  obtain ⟨B,hB,hw⟩ := charts J hν hR hj h2 hs hε' w k
  refine ⟨C*B,?_⟩
  filter_upwards [hw,hc] with N hN hF
  obtain ⟨F,G,h₁,h₂,h₃,h₄,h₅⟩ := hN
  have ht' := hF F G h₁ h₂ h₃ h₄ a ha
  rw [h₅,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,div_le_iff₀ hB] at ht'
  exact ht'.trans_eq (by ring)

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
