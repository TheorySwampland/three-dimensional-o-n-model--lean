module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The terminal depth is chosen before the repetitions begin. On
the stationary shoulders the initial pair already agrees with the
straight one. On the rest the last paid height covers the displacement
and the prescribed recovery depth. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse.Short

variable {L ε η T B m δ ρ x D A : ℝ} {i : Pair L} {J : ℕ} {r : ℤ}

theorem final_span (hD : 0 < D) (T : ℝ) : T ≤ 2 * Layer.span (Layer.stop D T) := by
  let n := Layer.stop D T
  have h : D + 4 * T ^ 2 + 2 ≤ height n := Layer.stop_spec D T
  apply le_of_sq_le_sq _ (mul_pos two_pos (Layer.span_pos _)).le
  rw [mul_pow, span_square]
  linarith only [h, hD, sq_nonneg T]

namespace Shoulder

variable (b : Shoulder δ η ρ J) (a : Repeated i.val T ε η m) (hB : 0 < B)

theorem recovered (hT : T ≤ 2 * Layer.span J) (hd : D + 4 * T ^ 2 ≤ height J)
    (hx : 2 * δ ≤ depth L x) :
    (b.finalPair a hB).val.g x ≤ -D ∧ 2 + D ≤ (b.finalPair a hB).val.k x := by
  obtain ⟨hu, hl⟩ := a.run hB (J + 1) x
  have hg := b.full a.top hB hT hx
  have hk := b.full a.bottom hB hT hx
  rw [finalPair, Drop.upper_growth, Drop.lower_growth]
  have he : (b.endMove B L).bottom.val x = (b.endMove B L).top.val x := rfl
  rw [he]
  constructor
  · linarith only [hu, hg, (abs_le.mp (a.upper x)).2, hd]
  · linarith only [hl, hk, (abs_le.mp (a.lower x)).1, hd]

theorem below (hD : 0 < D) (hT : T ≤ 2 * Layer.span J)
    (hd : D + 4 * T ^ 2 ≤ height J) (hm : 2 * δ ≤ m) :
    b.finalPair a hB ≤ flat (b.finalPair a hB).val.length := by
  have hle : b.finalPair a hB ≤ i :=
    (b.finish a hB).le.trans (Drop.run_le _ _ _)
  have h (x : ℝ) :
      (b.finalPair a hB).val.g x ≤ 0 ∧ 2 ≤ (b.finalPair a hB).val.k x := by
    rcases le_total (2 * δ) (depth L x) with hx | hx
    · obtain ⟨hu, hl⟩ := b.recovered a hB hT hd hx
      exact ⟨hu.trans (neg_nonpos.mpr hD.le), (le_add_of_nonneg_right hD.le).trans hl⟩
    have hu := a.tracks.top.stationary x (hx.trans hm)
    have hl : 2 - i.val.k x = 0 := a.tracks.bottom.stationary x (hx.trans hm)
    exact ⟨(hle.1 x).trans_eq hu, (sub_eq_zero.mp hl).trans_le (hle.2 x)⟩
  exact ⟨fun x => (h x).1, fun x => (h x).2⟩

theorem extension (a : Repeated i.val T ε η m) (s : Schedule T η B r (Layer.stop D T))
    (b : Shoulder δ η ρ (Layer.stop D T)) (he : 0 < ε) (hD : 0 < D)
    (hm : 2 * δ ≤ m) (hA : 2 * δ ≤ A) :
    Extension i (b.finalPair a s.length) (a.move s.length) T 1536 ε A D
      (2 * (2 * (24 * reach B δ (Layer.stop D T)) * height (Layer.stop D T))) ρ r := by
  have hd : D + 4 * T ^ 2 ≤ height (Layer.stop D T) :=
    (le_add_of_nonneg_right two_pos.le).trans (Layer.stop_spec D T)
  have hT := final_span hD T
  refine ⟨fun j hj => a.stage s hj, fun j _ => a.size s he j,
    b.finish a s.length, b.endpoint a s.length, b.below a s.length hD hT hd hm, ?_⟩
  intro x hx hx'
  exact (b.recovered a s.length hT hd (hA.trans (le_depth.mpr
    ⟨hx, le_sub_comm.mp hx'⟩))).2

end Shoulder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
