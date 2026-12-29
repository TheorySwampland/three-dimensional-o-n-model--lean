module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Produce all signed charts for one word with a common normalization and positive primary trace. -/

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

private theorem budget {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {M : Spectrum.Layer ν 1 H'}
    (p : ∀ e : Bool, Panel L A B e) (q : ∀ d : Bool, Panel M A B d) :
    ∃ C : ℝ, 0 < C ∧ (∀ e, (p e).budget ≤ C) ∧ (∀ d, (q d).budget ≤ C) ∧
      ∀ e d, (p e).budget + (q d).budget ≤ C := by
  let a := max (p false).budget (p true).budget
  let b := max (q false).budget (q true).budget
  have ha (e) : (p e).budget ≤ a := by cases e; exact le_max_left _ _; exact le_max_right _ _
  have hb (d) : (q d).budget ≤ b := by cases d; exact le_max_left _ _; exact le_max_right _ _
  have ha₀ := (p false).budget_nonneg.trans (ha false)
  have hb₀ := (q false).budget_nonneg.trans (hb false)
  refine ⟨a+b+1,by positivity,fun e => ?_,fun d => ?_,fun e d => ?_⟩
  · linarith only [ha e,hb₀]
  · linarith only [hb d,ha₀]
  · linarith only [ha e,hb d]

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
        (J.repLow R (weight (screen (J.modes hR hj h2) k)
          (boosted (J.modes hR hj h2) a) N) (L.V w)) / C := by
  let M := Spectrum.Lattice.layer hν 1
  obtain ⟨K',_,_,_,_,_,⟨J'⟩⟩ := M.exists_joint
  have hx := J'.axial hν (by decide : (0:Fin 3) ≠ 1)
  have hy := J'.axial hν (by decide : (2:Fin 3) ≠ 1)
  let p : ∀ e : Bool, Panel L (left w) w.letters e
    | false => primary L w
    | true => (panel hν L (left w) w.letters true).some
  let q (d : Bool) := (panel hν M (left w) w.letters d).some
  obtain ⟨C,hC,hp,hq,hb⟩ := budget p q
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

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
