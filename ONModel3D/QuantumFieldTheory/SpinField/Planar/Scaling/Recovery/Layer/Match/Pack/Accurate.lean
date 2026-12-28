module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Shift
import Mathlib.Tactic.Linarith

/-! A deterministic family of positive physical tests. It
suffices to check the one-color second moments only at the origin
of the whole lattice. All local free volumes are then calibrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open MeasureTheory StatisticalMechanics Critical QFTInfra.Foundation
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Stress.Fixed.Construction.Signal (variance)
open Stair (Accurate Region)
open NonGaussian (betaChi)

def UnitVariance (ν : State) (l : ℕ) (f : RealTest) (t : ℝ) : Prop :=
  ((∫ σ, Stair.field ν 0 l f 0 0 σ ^ 2 ∂ν.toMeasure)-1)^2 ≤ (t^2)^2/12

variable {ν : State} {K A B α C t : ℝ}

theorem accurate (r : Rates ν K A B) (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hp : 0 < t) (hb : t ≤ 1) :
    ∃ N u : ℕ, 1 ≤ N ∧ 1 ≤ u ∧ ∀ {J : Type} [Fintype J] {l : ℕ}
      {p : J → Point 2} {s : ℝ} {g : J → RealTest},
      N ≤ Fintype.card J → Arrangement u p s → 1 ≤ (width l:ℝ)*s →
      (∀ j, Supported (p j) s (g j)) → (∀ j, UnitVariance ν l (g j) t) →
      ∀ π o i, Region π o l i → Accurate ν π o l g i t := by
  obtain ⟨N,u,hN,hu,h⟩ := Energy.concentration r a ht 4
    (show 0 < (t^2)^2 by positivity)
  refine ⟨N,u,hN,hu,?_⟩
  intro J _ l p s g hJ hd hl hg hm π o i hπ
  let c := fun j => center o l i + anchor l (p j)
  let w := fun j => weight ν l (p j) (g j)
  have he (j : J) (k : Fin 2) :
      ((∫ σ, Energy.reading (c j) (radius l s) (w j) k σ ^ 2 ∂ν.toMeasure) - 1)^2 ≤
        (t^2)^2/12 := by
    unfold c w
    rw [(hg j).moment (hd.center j) hd.small a.free o l k i]
    exact hm j
  have hw (j : J) : variance ν (box (radius l s)) (w j) ≤ 4 := by
    have hh : (t^2)^2 ≤ 1 := pow_le_one₀ (sq_nonneg t) (pow_le_one₀ hp.le hb)
    exact small a.free ((hg j).weight_nonneg ν l) (by linarith only [hh] :
      (t^2)^2/12 ≤ 1) (he j 0)
  have hq := h (π := π) (o := c) (w := w) hJ le_rfl (radius_pos l s)
    (fun j => covered hπ hl hd.wall (hd.center j))
    (fun j k hj => separated hl (hd.apart j k hj) _) hw he
  have hf : Stair.probe ν o l g i =
      fun j => Energy.reading (c j) (radius l s) (w j) := by
    funext j k σ
    exact (hg j).shifted (hd.center j) hd.small ν o l k i σ
  rw [Accurate,hf]
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
