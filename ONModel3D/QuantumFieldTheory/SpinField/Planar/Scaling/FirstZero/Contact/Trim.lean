module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict.Defect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Cut a strip out of a fixed window. For each fixed strip the
concentrating windows eventually miss both closed outer supports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Filter QFTInfra.Foundation

variable {D : Set (Point 2)} {f g : RealTest} {s : ℕ → RealTest}

private theorem support_subset (hf : Window f) (h : ∀ y, f y ≤ g y) :
    tsupport ⇑f ⊆ tsupport ⇑g := by
  refine closure_mono fun y hy => ?_
  exact ((lt_of_le_of_ne (hf.2 y) (Ne.symm hy)).trans_le (h y)).ne'

theorem Remainder.inside (hs : Remainder g s) (hg : Local.Inside D g) (n : ℕ) :
    Local.Inside D (s n) :=
  ⟨hs.1 n, (support_subset (hs.1 n) (hs.2.1 n)).trans hg.2⟩

private theorem apart_sum {p : ℕ → RealTest} {x : Point 2}
    (hp : Concentrates p x) (hf : Side.Above x 0 f) (hg : Side.Below x 0 g) :
    ∀ᶠ j in atTop, Apart (p j) (f + g) := by
  obtain ⟨_, a, ha, hf⟩ := hf
  obtain ⟨_, b, hb, hg⟩ := hg
  have hu : tsupport ⇑f ⊆ {y : Point 2 | a ≤ y 0} :=
    closure_minimal (fun y hy => (hf y hy).le) (isClosed_le continuous_const (continuous_apply 0))
  have hv : tsupport ⇑g ⊆ {y : Point 2 | y 0 ≤ b} :=
    closure_minimal (fun y hy => (hg y hy).le) (isClosed_le (continuous_apply 0) continuous_const)
  filter_upwards [hp.2 _ (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))] with j hj
  refine Set.disjoint_left.mpr fun y hy hfg => ?_
  have hd := (norm_le_pi_norm (y-x) 0).trans_lt ((norm_le_radius _).trans_lt (hj y hy))
  rw [Pi.sub_apply, Real.norm_eq_abs, lt_min_iff] at hd
  rcases tsupport_add ⇑f ⇑g hfg with h | h
  · have h' : a ≤ y 0 := hu h
    linarith only [h', (abs_lt.mp hd.1).2]
  · have h' : y 0 ≤ b := hv h
    linarith only [h', (abs_lt.mp hd.2).1]

theorem trim (hg : Window g) {p : ℕ → RealTest} {x : Point 2} (hp : Concentrates p x) :
    ∃ u s : ℕ → RealTest, Remainder g s ∧ (∀ n, g = u n + s n) ∧
      (∀ n, Window (u n)) ∧ (∀ n, tsupport ⇑(u n) ⊆ tsupport ⇑g) ∧
      ∀ n, ∀ᶠ j in atTop, Apart (p j) (u n) := by
  obtain ⟨u, v, s, hu, hv, hs, hle, he, hz⟩ := Side.cut x hg
  have hw n := window_add (hu n).1 (hv n).1
  refine ⟨fun n => u n + v n, s, ⟨hs, hle, hz⟩, he, hw, fun n => ?_,
    fun n => apart_sum hp (hu n) (hv n)⟩
  refine support_subset (hw n) fun y => ?_
  rw [he n]
  exact le_add_of_nonneg_right ((hs n).2 y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
