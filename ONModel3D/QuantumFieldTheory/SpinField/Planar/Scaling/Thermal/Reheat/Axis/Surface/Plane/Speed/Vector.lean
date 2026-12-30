module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Spectral.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Chart
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spectral cutoff can be selected before the row law. Only
the finite contour budgets in the proof depend on the law and
the chosen half-word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed

open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Equator.Loop.Time.Lower
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

open Set Filter MeasureTheory
open Sharp.Rapidity

variable {ν : Grid.Law} {t j : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : Spectrum.Layer ν 0 H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] {A B : List Spectrum.Letter} {e d : Bool} {R s : ℝ}
    (J : Spectrum.Joint L K) (hν : IsReflectionPositiveState ν.toMeasure) {η A₀ ε : ℝ}

include hν in
theorem charts (hR : 1 ≤ R) (hj : J.Axial 1) (h2 : J.Axial 2)
    (hs : 1+3*R^(-(1/2:ℝ)) ≤ s) (he : ε < 1)
    (w : Spectrum.HalfWord 0) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ F G : Bool → Chart,
      (∀ e, Face s (F e)) ∧ (∀ d, Face s (G d)) ∧
      Consistent (R^(-(1/4:ℝ))) N F G ∧
      (∀ z v : ℂ, (1-ε)*s ≤ z.re-s*|v.im| →
        ‖F false z v‖ ≤ Real.exp (-(N:ℝ)*((1-ε)*k))) ∧
      ∀ a : ℝ, F false (cosine a) (sine a) = inner ℂ (L.V w)
        (J.repLow R (Sharp.Rapidity.weight (screen (J.modes hR hj h2) k)
          (boosted (J.modes hR hj h2) a) N) (L.V w)) / C := by
  let M := Spectral.Lattice.layer hν 1
  obtain ⟨K',_,_,_,_,_,⟨J'⟩⟩ := M.exists_joint
  have hx := Trace.joint_axial J' hν (by decide : (0:Fin 3) ≠ 1)
  have hy := Trace.joint_axial J' hν (by decide : (2:Fin 3) ≠ 1)
  let p : ∀ e : Bool, Panel L (left w) w.letters e
    | false => primary L w
    | true => (panel hν L (left w) w.letters true).some
  let q (d : Bool) := (panel hν M (left w) w.letters d).some
  obtain ⟨C,hC,hp,hq,hb⟩ := Sharp.Rapidity.budget p q
  have hp' : ∀ᶠ N : ℕ in atTop, ∀ e, (p e).margin ≤ N :=
    eventually_all.mpr fun e => eventually_ge_atTop _
  have hq' : ∀ᶠ N : ℕ in atTop, ∀ d, (q d).margin ≤ N :=
    eventually_all.mpr fun d => eventually_ge_atTop _
  refine ⟨C,hC,?_⟩
  filter_upwards [hp',hq',eventually_gt_atTop (0:ℕ)] with N h₁ h₂ hN
  refine ⟨fun e => (p e).scaled J hR hj h2 k C N,fun d => (q d).scaled J' hR hx hy k C N,
    fun e => (p e).scaled_face J hR hj h2 hs k hC (hp e) N,
    fun d => (q d).scaled_face J' hR hx hy hs k hC (hq d) N,
    consistent J J' p q hR hj h2 hx hy k hC hb hN h₁ h₂,fun z v h =>
      primary_bound J hR hj h2 hs he w k hC (hp false) N h,fun a => ?_⟩
  change (primary L w).chart J hR hj h2 k N (cosine a) (sine a) / C = _
  rw [primary_chart,retained_real _ hR]

theorem uniform_vector {η : ℝ} (hη : 0 < η) :
    ∃ (S : ℝ) (hS : 1 ≤ S), ∀ {ν : Grid.Law} {H : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {L : Spectrum.Layer ν 0 H} {K : Type} [TopologicalSpace K] [CompactSpace K]
      [T2Space K] [MeasurableSpace K] [BorelSpace K] (J : Spectrum.Joint L K),
      IsReflectionPositiveState ν.toMeasure → ∀ (hj : J.Axial 1) (h2 : J.Axial 2),
      Vector (J.modes hS hj h2) η := by
  obtain ⟨ε,A,hε,hε',hA,hdir⟩ := direction hη
  obtain ⟨σ,hσ,hcont⟩ := continuation hε hε' hA
  obtain ⟨R,hR,hRσ⟩ := Sharp.cutoff hσ
  let s := 1+σ
  have hs : 1+3*R^(-(1/2:ℝ)) ≤ s := add_le_add_right hRσ _
  have hδ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) (-(1/4:ℝ))
  obtain ⟨haxis,γ,hγ,ht⟩ := hcont (s := s) (by unfold s; linarith) le_rfl hδ
  obtain ⟨S,hS,hSR,hSγ⟩ := shrink hR hγ
  refine ⟨S,hS,?_⟩
  intro ν H _ _ _ L K _ _ _ _ _ J hν hj h2
  refine subband J hR hS hj h2 hSR hSγ ?_
  intro u hu hq
  let D := J.modes hR hj h2
  refine hdir _ _ _ (J.energy_nonneg u) ?_
  intro a ha
  refine Sharp.Rapidity.close_threshold (sub_pos.mpr hε') (Sharp.Rapidity.nonneg_real D hs (haxis a ha) u) ?_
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed
end
