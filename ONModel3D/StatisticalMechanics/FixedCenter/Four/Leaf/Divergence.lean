module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Forward

/-! Local identities for the derivative of the angular gain and the
weighted divergence of the central velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

theorem second_gain (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (fun R => partialD (gain u v α t s) R i)
      (partialD (fun R => w u v α t s R i) T i +
        partialD (fun R => z u v α t s R i) T i) T i :=
  ((partial_w u v ha t hs hT i).self.add (partial_z u v ha t hs hT i).self).congr hT
    (fun _ hR => gradient u v ha t hs hR i)

theorem divergence_z (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    let m := density u v α 0 s
    partialD (fun R => m R * z u v α t s R i) T i / m T =
      spaceRate u v α 0 s T i * z u v α t s T i + partialD (fun R => z u v α t s R i) T i := by
  intro m
  have hd := (partial_density u v ha 0 hs hT i).mul (partial_z u v ha t hs hT i).self
  have hp : 0 < m T := density_pos _ _ _ _ _ _
  unfold m
  rw [hd.eq, div_eq_iff hp.ne']
  ring

theorem timeRate_diff (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :
    timeRate u v α t s T i - timeRate u v α 0 s T i = -central u v α t s T i / s := by
  unfold timeRate central
  ring

theorem flux_difference (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    let d := drift u v α 0 s T i
    let p := spaceRate u v α 0 s T i
    let x := w u v α t s T i
    let y := z u v α t s T i
    let x' := partialD (fun R => w u v α t s R i) T i
    let y' := partialD (fun R => z u v α t s R i) T i
    (-central u v α t s T i) / s = 1/2 * (y'-x') +
      (p+x+y) * (1/2*p-d + 1/2*(y-x)) - p*(1/2*p-d) := by
  have hx := (partial_w u v ha t hs hT i).self
  have hy := (partial_z u v ha t hs hT i).self
  have hg := ((partial_flux u v ha 0 hs hT i).add ((hy.sub hx).const_mul (1/2))).congr
    (g := fun R => flux u v α t s R i) hT (fun _ _ => flux_add _ _ _ _ _ _ _)
  have he := (partial_flux u v ha t hs hT i).eq.symm.trans hg.eq
  rw [spaceRate_add, flux_add, flux_eq] at he
  dsimp only
  rw [← timeRate_diff]
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
