module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Mirror.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate the mirror gain along the overlapping time windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Mirror

open MeasureTheory NonGaussian Stress.Fixed

local notation "Ω" => SpinConfiguration 2

/-- The source and three radii in lattice units. -/
structure Image where
  source : Observable
  radius : ℕ
  height : ℕ
  wall : ℕ

structure Valid (r₀ : ℕ) (d c : ℝ) (Y : Image) : Prop where
  start : r₀ ≤ Y.radius
  far : 2*Y.radius ≤ Y.height
  inside : Y.height ≤ Y.wall
  ratio : (Y.height:ℝ)/Y.wall ≤ d^c
  localize : Wall.Local 0 Y.radius Y.source
  unit : ∀ σ, Y.source σ ≤ 1

/-- All the previous alarms in a table have the same upper bound. -/
def Priced {ι : Type} (X : ι → Image) (U : ℝ) : Prop :=
  ∀ a, Wall.cost 0 (X a).wall (X a).source ≤ U

theorem Valid.initial {r₀ : ℕ} {d c : ℝ} {Y : Image} (h : Valid r₀ d c Y) :
    Wall.cost 0 Y.wall Y.source ≤ 1 := by
  have h' := h.localize.extend ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (h.far.trans h.inside))
  refine (h'.cost_le (G := fun _ => 1) (.of_continuous continuous_const) h.unit).trans_eq ?_
  simp [Wall.cost]

theorem stages {ν : ProbabilityMeasure Ω} {g c : ℝ} {M n : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hg : 0 < g) (hc : 0 < c)
    (hM : 1 ≤ M) (hn : 10*(M:ℝ) ≤ g*n) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ δ > (0:ℝ), ∀ {d : ℝ}, 0 < d → d ≤ δ →
    ∀ {ι : Type} (X : ℕ → ℕ → ι → Image),
      (∀ v i, v+i ≤ n → ∀ a, Valid r₀ d c (X v i a)) →
      (∀ v i, v+i < n → ∀ U : ℝ, 0 ≤ U → Priced (X v i) U → Priced (X v (i+1)) U →
        ∀ a, Shell.mirror ν (X (v+1) i a).source (X (v+1) i a).height ≤ d^(6*g)*U + d^((100*(M:ℝ))/3)) →
      Priced (X n 0) (d^(8*(M:ℝ))) := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨r₀,hr₀,δ,hδ,hs⟩ := shell hν hg (by positivity : 0 < 100*(M:ℝ)) hc
  obtain ⟨ε,hε,_,hε'⟩ := absorb_log 2 0 (by positivity : 0 < 5*g)
  refine ⟨r₀,hr₀,min δ (min ε (1/4)),by positivity,?_⟩
  intro d hd hd' ι X hX hstep
  obtain ⟨hdδ,hh⟩ := le_min_iff.mp hd'
  obtain ⟨hdε,hd₁⟩ := le_min_iff.mp hh
  have hsmall : d^(5*g) ≤ 1/2 := by
    have ht := hε' _ hd hdε
    rw [pow_zero,mul_one] at ht
    linarith only [ht]

  let price : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 1
    (fun _ y => d^(5*g)*y + d^(25*(M:ℝ)))
  have he (v : ℕ) : price (v+1) = d^(5*g)*price v + d^(25*(M:ℝ)) := rfl
  have hp (v) : 0 ≤ price v := by
    induction v with
    | zero => exact zero_le_one
    | succ v ih => rw [he]; positivity
  have hbound (v i : ℕ) (hi : v+i ≤ n) : Priced (X v i) (price v) := by
    induction v generalizing i with
    | zero => exact fun a => (hX 0 i hi a).initial
    | succ v ih =>
      intro a
      have hx := hX (v+1) i hi a
      have hm := hstep v i (by omega) _ (hp v) (ih i (by omega)) (ih (i+1) (by omega)) a
      have hw := hs hd hdδ (hp v) hx.start hx.far hx.inside hx.ratio hx.localize hx.unit hm
      rw [show 100*(M:ℝ)/4 = 25*(M:ℝ) by ring] at hw
      exact hw
  have hfinal := absorb hd hd₁ hM hn hsmall (fun v _ => price v)
    (fun _ _ => le_rfl) (fun v _ _ => by rw [max_self,he])
  exact fun a => (hbound n 0 le_rfl a).trans hfinal

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
