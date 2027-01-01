module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Meets

/-! The endpoint intersections use the same diameter as the
two continuous intersections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Real

variable {θ d u h C : ℝ}

theorem Scene.meet_ends (e : Scene θ d u h) (hc : 50000 ≤ C) (b : ℝ) :
    Sweep C h (fun r => cap (θ,r) d b ∩ cap (θ,r) d (b+u))
      (fun r => cap (θ,r) d (b-u) ∩ cap (θ,r) d b) (concaveChart θ d b u) := by
  have hw : Steps u (Icc 0 u) :=
    ⟨left_mem_Icc.mpr e.angle.1.le,right_mem_Icc.mpr e.angle.1.le,Subset.rfl⟩
  have h₁ := band_sub b hw hw.right
  have h₂ : b ∈ band b u := by simpa only [add_zero] using band_add b hw hw.left
  have h₃ := band_add b hw hw.right
  refine sweep e.base e.turn e.positive hc (e.inner_guide b) ?_ ?_ ?_ ?_
  · refine e.inner (f := fun P => P b ∧ P (b+u))
      ((single e.base e.turn _).inter (single e.base e.turn _)) ?_
      (fun _ _ _ => Iff.rfl) (fun _ hh => ⟨hh.1,.inr hh.2⟩) (fun _ hh => ⟨hh _ h₂,hh _ h₃⟩)
    intro P Q hp he
    exact ⟨hp _ h₂ he.1,hp _ h₃ he.2⟩
  · refine e.inner (f := fun P => P (b-u) ∧ P b)
      ((single e.base e.turn _).inter (single e.base e.turn _)) ?_
      (fun _ _ _ => Iff.rfl) (fun _ hh => ⟨hh.2,.inl hh.1⟩) (fun _ hh => ⟨hh _ h₁,hh _ h₂⟩)
    intro P Q hp he
    exact ⟨hp _ h₁ he.1,hp _ h₂ he.2⟩
  · rintro r hr x ⟨ha,hb⟩
    exact (e.inner_side hr b x).mpr (compare (e.view hr) ⟨e.angle.1.le,e.angle.2⟩
      ha.2 (fun he => hb ⟨he,ha.1⟩))
  rintro r hr x ⟨ha,hb⟩ hm
  exact (compare_neg (e.view hr) ⟨e.angle.1.le,e.angle.2⟩ ha.1
    (fun he => hb ⟨ha.2,he⟩)).not_gt ((e.inner_side hr b x).mp hm)

def pairChart (θ d b u : ℝ) := line b (front θ d b u) (back θ d b u)

theorem Scene.pair_disks (e : Scene θ d u h) (hc : 50000 ≤ C) (b : ℝ) :
    Sweep C h (fun r => cap (θ,r) d (b+u))
      (fun r => cap (θ,r) d (b-u)) (pairChart θ d b u) := by
  have hg := guide (e.front_grows b u) (e.back_grows b u) b
  have hw : Steps u (Icc 0 u) :=
    ⟨left_mem_Icc.mpr e.angle.1.le,right_mem_Icc.mpr e.angle.1.le,Subset.rfl⟩
  have hr (v : ℝ) (hv : v = b+u ∨ v = b-u) :
      Drawn θ d h (pairChart θ d b u) (fun r => cap (θ,r) d v) := by
    have hh : v ∈ band b u := hv.elim
      (fun he => he.symm ▸ band_add b hw hw.right) (fun he => he.symm ▸ band_sub b hw hw.right)
    refine ⟨single e.base e.turn _,band b u,fun P => P v,?_,fun _ _ _ => Iff.rfl,?_⟩
    · intro P Q hd
      exact hd v hh
    intro r ht
    have ha : score θ d r ((pairChart θ d b u).start r) v = 0 := by
      rcases hv with rfl|rfl
      · exact front_eq (e.view ht) b u
      exact (ends_equal ..).trans (front_eq (e.view ht) b u)
    have hb : score θ d r ((pairChart θ d b u).finish r) v = 0 := by
      rcases hv with rfl|rfl
      · exact back_eq (e.view ht) b u
      exact (ends_equal ..).trans (back_eq (e.view ht) b u)
    exact ⟨fun _ hi => close_line (e.view ht) e.positive e.span (abs_of_pos e.angle.1).le
      (abs_of_pos e.angle.1).le hi,⟨ha.le.not_gt,ha.ge⟩,⟨hb.le.not_gt,hb.ge⟩⟩
  have hs (r : ℝ) (hr : r ∈ Latitude.widths) (x : ℂ) :=
    line_side (p := front θ d b u) (q := back θ d b u) (r := r)
      ((e.view hr).exit_pos ..) ((e.view hr).exit_pos ..) b x
  refine sweep e.base e.turn e.positive hc hg (hr _ (.inl rfl)) (hr _ (.inr rfl)) ?_ ?_
  · exact fun _ ht _ hx => (hs _ ht _).mpr (compare (e.view ht) ⟨e.angle.1.le,e.angle.2⟩ hx.1 hx.2)
  exact fun _ ht _ hx hm => (compare_neg (e.view ht) ⟨e.angle.1.le,e.angle.2⟩ hx.1 hx.2).not_gt
    ((hs _ ht _).mp hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
