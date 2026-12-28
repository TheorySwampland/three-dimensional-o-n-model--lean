module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Low
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! Four-label switching on a common neutral background. Specializing
to the empty background gives the ordinary Wick bound. One common
dipole suffices for the six-label estimate with two auxiliary sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open Filter NonGaussian Threshold StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay
open PhaseDiagram.Threshold (Side project)
open Growth (table triple)
open XY (evaluation fourier)
open Trail (word)

variable {I V E : Type} {h : ℝ}

private theorem word_cons (p : I → V) (x : I) (P : Multiset I) :
    word p (x ::ₘ P) = evaluation (p x) * word p P := by
  rw [word,word,Multiset.map_cons,Multiset.prod_cons]

private theorem switch_fourier [Fintype V] [Fintype E] (g : Bridge.Graph V E)
    (W U : XY.Charge V) (x y u v : V) :
    fourier g.charge g.coupling
        ((evaluation x * (evaluation y * W)) / (evaluation u * (evaluation v * U))) *
      fourier g.charge g.coupling (W/U) ≤
    fourier g.charge g.coupling ((evaluation y * W) / (evaluation v * U)) *
      fourier g.charge g.coupling ((evaluation x * W) / (evaluation u * U)) +
    fourier g.charge g.coupling ((evaluation y * W) / (evaluation u * U)) *
      fourier g.charge g.coupling ((evaluation x * W) / (evaluation v * U)) := by
  let A := (evaluation x * (evaluation y * W)) / (evaluation u * (evaluation v * U))
  have he : A / (W/U) = evaluation x * evaluation y / (evaluation u * evaluation v) := by
    unfold A
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  refine (Bridge.fourier_switch g g.nonneg A (W/U) x y u v he).trans_eq ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ ?_))
    (congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ ?_))
  all_goals
    try unfold A
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel

theorem cross (hh : 0 < h) (P M : Multiset Site) (hc : P.card = M.card) (x y u v : Site) :
    table 0 1 (state h) (x ::ₘ y ::ₘ P) (u ::ₘ v ::ₘ M) * table 0 1 (state h) P M ≤
    table 0 1 (state h) (y ::ₘ P) (v ::ₘ M) * table 0 1 (state h) (x ::ₘ P) (u ::ₘ M) +
    table 0 1 (state h) (y ::ₘ P) (u ::ₘ M) * table 0 1 (state h) (x ::ₘ P) (v ::ₘ M) := by
  have ht (A B : Multiset Site) (he : A.card = B.card) :
      Tendsto (fun L => finite hh id L A B) atTop (nhds (table 0 1 (state h) A B)) := by
    simpa only [balanced,ite_eq_left he,Multiset.map_id] using finite_limit hh id A B
  refine le_of_tendsto_of_tendsto'
    ((ht _ _ (by simp [hc])).mul (ht P M hc))
    (((ht _ _ (by simp [hc])).mul (ht _ _ (by simp [hc]))).add
      ((ht _ _ (by simp [hc])).mul (ht _ _ (by simp [hc])))) fun L => ?_
  simp only [finite,site_eq,word_cons]
  exact switch_fourier (rotor L hh.le).graph _ _ _ _ _ _

theorem wick (hh : 0 < h) (x y u v : Site) :
    table 0 1 (state h) {x,y} {u,v} ≤
    twoPoint (state h) (v-y) * twoPoint (state h) (u-x) +
      twoPoint (state h) (u-y) * twoPoint (state h) (v-x) := by
  have ht := cross hh 0 0 rfl x y u v
  rw [Growth.table_zero,mul_one] at ht
  rw [← single hh y v,← single hh x u,← single hh y u,← single hh x v]
  exact ht

theorem six (hh : 0 < h) (x y u v : Site) :
    table 0 1 (state h) {x,x,u} {v,y,y} * twoPoint (state h) (y-x) ≤
      table 0 1 (state h) {u,x} {v,y} * Charge.kernel (state h) (x-y) +
      triple 0 1 (state h) y u x * triple 0 1 (state h) x v y := by
  have ht := cross hh {x} {y} rfl x u y v
  rw [single hh x y] at ht
  rw [← double hh x y,triple,triple,Growth.table_flip _ _ _ {y,y} {u,x}]
  have h₁ : ({x,x,u} : Multiset Site) = x ::ₘ u ::ₘ {x} := by
    simp only [Multiset.insert_eq_cons,← Multiset.singleton_add]
    ac_rfl
  have h₂ : ({v,y,y} : Multiset Site) = y ::ₘ v ::ₘ {y} := by
    simp only [Multiset.insert_eq_cons,← Multiset.singleton_add]
    ac_rfl
  rw [h₁,h₂]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
