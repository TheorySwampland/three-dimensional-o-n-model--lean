module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Moves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the shortest admissible inner radius. It is negligible in
physical units, yet the original local observable and all intermediate
prices are controlled starting from this radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open scoped Topology

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X : ℕ → Observable} {k : ℕ}

theorem length (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (h : PowerPrice u N X k) :
    ∃ C > (0:ℝ), ∃ m : ℕ → ℕ, (∀ i, 0 < m i) ∧
      Tendsto (fun i => (m i:ℝ)/N i) u (𝓝 0) ∧
      ∀ d > (0:ℝ), ∀ᶠ i in u, IsBoundedObservable (X i) ∧
        DependsOn (X i) (box (m i) : Set Site) ∧ Window (N i) (X i) k C (m i) ⌊d*N i⌋₊ := by
  classical
  obtain ⟨C,hC,hw⟩ := windows ht hn h
  obtain ⟨_,_,hx⟩ := h
  let good (i e : ℕ) := 0 < e ∧ DependsOn (X i) (box e : Set Site) ∧
    Window (N i) (X i) k C e (N i)
  have ha (a : ℝ) (ha : 0 < a) : ∀ᶠ i in u, good i ⌊a*N i⌋₊ := by
    filter_upwards [hx a ha,hw a ha 1 one_pos,ratio_room hn ha] with i hi hj hk
    exact ⟨hk.2.1,hi.2.1,by simpa using hj⟩
  let m (i : ℕ) := if hi : ∃ e, good i e then Nat.find hi else 1
  refine ⟨C,hC,m,?_,?_,?_⟩
  · intro i
    unfold m
    split
    · exact (Nat.find_spec ‹∃ e, good i e›).1
    exact Nat.one_pos
  · refine tendsto_order.mpr ⟨fun a ha => .of_forall fun i => ha.trans_le (by positivity),?_⟩
    intro b hb
    filter_upwards [ha _ (half_pos hb),
      (radius_limit hn (half_pos hb)).eventually_lt_const (half_lt_self hb)] with i hi hj
    have he : ∃ e, good i e := ⟨_,hi⟩
    have hl : m i ≤ ⌊b/2*N i⌋₊ := by
      rw [show m i = Nat.find he from dite_eq_left he]
      exact Nat.find_min' he hi
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl)
      (Nat.cast_nonneg (N i))) hj
  intro d hd
  filter_upwards [ha 1 one_pos,hx 1 one_pos,hw 1 one_pos d hd] with i hi hj hk
  have he : ∃ e, good i e := ⟨_,hi⟩
  have hm : good i (m i) := by
    rw [show m i = Nat.find he from dite_eq_left he]
    exact Nat.find_spec he
  refine ⟨hj.1,hm.2.1,?_⟩
  intro s hs hl
  rcases le_total s (N i) with ha'|ha'
  · exact hm.2.2 s hs ha'
  exact hk s (by simpa using ha') hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
