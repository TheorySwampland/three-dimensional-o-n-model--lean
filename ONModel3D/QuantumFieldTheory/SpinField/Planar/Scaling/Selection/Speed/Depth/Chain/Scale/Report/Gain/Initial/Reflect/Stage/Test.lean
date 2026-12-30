module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Layout
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At successive thresholds all current tests are dominated by the previous ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {x y : Layer A} {v : Parameters}
    {K M m r t R : ℕ} {θ ζ U : ℝ} {X Y : Level K}
    {j : Fin (K^2+1)} {e : Bool × Bool} {z : Site}

variable (F : Frame v β x m r R θ)

theorem Frame.earlier {l : ℕ} (h : Fits v m r R t X) (h' : Advance v M m r t ζ X Y)
    (h₀ : 64*(X.wall j+1) ≤ l) (h₁ : 2*(Y.bands.edge j + m + 1) ≤ l)
    (e : Bool × Bool) :
    Earlier v l (X.wall j) (F.test Y j e) (F.test X j e) := by
  refine ⟨⟨_,?_,F.read Y j e⟩,⟨_,h.margin j,F.read X j e⟩,?_,h₀⟩
  · omega
  exact signal_mono (h'.same j) (h'.wide j)
    (mul_le_mul_of_nonneg_left (v.rates.weaker h'.order) (by norm_num))

theorem Frame.test_small (h : Fits v m r R t X) (j : Fin (K^2+1)) (e : Bool × Bool) (z : Site) :
    expect x.p (F.test X j e ∘ Reference.shift z) ≤ v.d^(1/3:ℝ) ∧
    expect x.q (F.test X j e ∘ Reference.shift z) ≤ v.d^(1/3:ℝ) := by
  have hδ : ((box (X.bands.core j)).card:ℝ)*Real.sqrt v.d ≤ 4*v.d^X.exponent := by
    rw [Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left (v.rates.weaker (by norm_num : (3:ℝ)/8 ≤ 1/2))
      (Nat.cast_nonneg _)).trans ((h.tiny j).trans ?_)
    exact (v.rates.weaker (show X.exponent ≤ 1/3 by linarith only [v.rates.low,h.small])).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg v.rates.pos.le _) (by norm_num))
  rw [(F.read X j e).expect_shift F.base.hp,(F.read X j e).expect_shift F.base.hq]
  exact ⟨(F.rare.signal_mean hδ).trans (h.tiny j),(F.rare'.signal_mean hδ).trans (h.tiny j)⟩

theorem Frame.crowds {n R' : ℕ} (hp : Plan A v K m t θ ζ) (h : Fits v m r R t X)
    (hn : n ≤ v.n) (hR : n + m ≤ R') :
    both x.p x.q (box R') (crowd x.p x.q F.T θ (sqrt v.d) n K X.bands.gap) ≤ v.d^v.a := by
  have hr : v.n + m ≤ R := by have := h.outer; omega
  have hs (P : Letters A) :
      chance P (box R') (crowd x.p x.q F.T θ (sqrt v.d) n K X.bands.gap) ≤
      chance P (box R) (crowd x.p x.q F.T θ (sqrt v.d) v.n K X.bands.gap) := by
    rw [chance_real,chance_real,crowd_eq hR,crowd_eq hr]
    refine measureReal_mono ?_
    rintro w ⟨S,hS,hK,hpair⟩
    refine ⟨S,fun i hi => ?_,hK,hpair⟩
    obtain ⟨hi',he⟩ := Finset.mem_filter.mp (hS hi)
    exact Finset.mem_filter.mpr ⟨Critical.Cut.box_subset hn hi',he⟩
  exact crowd_both v.rates.pos hp.small hp.first
    ((hs x.p).trans (F.base.first.selection hp.uniform F.rare hp.last hr hp.volume hp.width
      hp.clear h.gap))
    ((hs x.q).trans (F.base.second.selection hp.uniform F.rare' hp.last hr hp.volume hp.width
      hp.clear h.gap))

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
