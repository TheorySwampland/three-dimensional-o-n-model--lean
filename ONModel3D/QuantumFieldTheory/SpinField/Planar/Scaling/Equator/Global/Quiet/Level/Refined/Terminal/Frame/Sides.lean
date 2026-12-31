module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Depth

/-! Orient the two open sides of the central graph and the crossing test by a common sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Filter Real Biarc
open scoped RealInnerProductSpace Topology

variable {f k : Frame} {h H C l a b L : ℝ} {z x : ℂ} {y : Space} {F E : Set ℂ}

theorem face_switch (e : Bool) (F E : Set ℂ) : face (!e) F E = (face e E F)ᶜ := by
  cases e <;> simp [face]

theorem sign_switch (e : Bool) (t : ℝ) : sign (!e) t = -sign e t := by
  cases e <;> simp [sign]

theorem sign_bound (e : Bool) (r s : ℝ) :
    |sign e r - sign e s| = |r-s| := by
  cases e
  · simp only [sign,Bool.false_eq_true,ite_false,neg_sub_neg,abs_sub_comm s r]
  rfl

theorem sign_continuous (e : Bool) (f : Frame) (a : ℝ) :
    Continuous (fun x => sign e (f.score a (stereo x))) := by
  cases e
  · exact (Strong.Hinge.continuous_score f a).neg
  exact Strong.Hinge.continuous_score f a

theorem Shoulder.side (g : Shoulder C h l a b z F E f k)
    (hx : ‖stereo x-f.base‖ < l) (hd : C*h < ‖stereo x-f.base‖)
    (e : Bool) (hu : 0 < sign e (profile f k a b (stereo x))) : x ∈ face e F E := by
  cases e
  · exact (g.outside x hx hd).2 (neg_pos.mp hu)
  exact (g.outside x hx hd).1 hu

theorem Shoulder.middle (g : Shoulder C h l a b z F E f k)
    (hx : ‖stereo x-f.base‖ ≤ C*h) (e : Bool)
    (hu : C^4*h^2 < sign e (f.score b (stereo x))) : x ∈ face e F E := by
  cases e
  · exact (g.central x hx).2 (lt_neg.mpr hu)
  exact (g.central x hx).1 hu

theorem Bend.across (g : Bend f k a b C h) (ha : |a| ≤ 10) (hb : |b| ≤ 10)
    (hc : 0 ≤ C*h) (hy : ‖y‖ = 1) (hx : ⟪f.tangent,y⟫ = 0)
    (hd : C*h < ‖y-f.base‖) (hu : ‖y-f.base‖ ≤ 1/100) (e : Bool) :
    0 < sign e (f.score b y) → 0 < sign e (k.score a y) := by
  have hh := g.meridian ha hb hc hy hx hd hu
  cases e
  · exact fun h => neg_pos.mpr (hh.2 (neg_pos.mp h))
  exact hh.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
