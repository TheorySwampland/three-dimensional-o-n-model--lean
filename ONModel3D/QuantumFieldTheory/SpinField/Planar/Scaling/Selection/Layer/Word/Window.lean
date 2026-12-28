module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Entry

/-! Control restart and stationary comparisons on the very same moving response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open scoped Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {n : ℕ → ℕ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {D : Detector A X} {L : Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {Λ : Reading.Exhaustion} {a : ℕ → ℝ} {y : ℕ → X}

variable {w J : ℕ → ℝ} {m : ℕ}

omit [NormedSpace ℝ X] in
theorem room (hw : PositiveScale l w) (hm : 0 < m)
    (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s) (hy : Tendsto y l (𝓝 0)) :
    PositiveScale l (scale y w m) ∧ Large l (scale y w m) n ∧
      ∀ᶠ s in l, ‖y s‖ ≤ scale y w m s := by
  have hs : Small l y w := ⟨hy,hw.zero,hw.pos.mono fun _ hi => hi.le⟩
  refine ⟨hs.positive hw.pos hm,?_,hs.nonneg.mono fun _ hi =>
    le_add_of_nonneg_right (pow_nonneg hi _)⟩
  intro j
  filter_upwards [(Weight.room hs hw.pos hm hJ hj).interior j,hn] with s h₁ h₂
  exact h₁.trans h₂

theorem depth_top (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s)
    (hj : window w =o[l] J) (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s) :
    Tendsto n l atTop := by
  obtain ⟨ha,hb,_⟩ := room (y := fun _ => (0:ℝ)) hw zero_lt_one hJ hj hn tendsto_const_nhds
  exact Compare.growing ha hb

theorem Approach.restart (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hw : PositiveScale l w) (hm : 0 < m)
    (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s)
    (hd : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N)
    (hv : Comparison l (scale (restartDisplacement D z) w m) Z₀ Λ t (fun s => z (s+1))) :
    Path.Move.Agree l (scale (displacement D z) w m)
      (Path.Move.values (t.drift (B.cylinders.operator D) r) (fun _ => displacement D z))
      (fun _ s => displacement D z (s+1)) := by
  have hd' (N : ℕ) : (fun s => restartDisplacement D z s - displacement D z s) =O[l]
      fun s => w s^N := by
    refine (hr N).congr_left fun s => ?_
    rw [restartDisplacement,displacement,sub_sub_sub_cancel_right]
  have hu := Path.Move.restart_bound hd hd'
  obtain ⟨ha,hb,hy⟩ := room hw hm hJ hj hn (hu.trans_tendsto hw.zero)
  have h₀ := h.compare (z' := fun s => z (s+1)) hs ha hb hy
    (Eventually.of_forall fun _ => rfl) hv
  exact Path.Move.restart (Base.drift_bound h.bound hs.growth _) hw hm hd hd' h₀.2

theorem Approach.stationary (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hw : PositiveScale l w) (hm : 0 < m)
    (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s)
    {p : ℕ → Letters A} (hy : Tendsto y l (𝓝 0))
    (hd : ∀ s, y s = D.read (p s) - D.read (z s 0))
    (hv : Comparison l (scale y w m) Z₀ Λ t (fun s _ => p s)) (i : ℤ) (S : Finset Site) :
    Accurate l y (scale y w m) (fun s => entries (p s)) (B.cylinders.words t r i) S := by
  obtain ⟨ha,hb,hy'⟩ := room hw hm hJ hj hn hy
  exact (h.compare (z' := fun s _ => p s) hs ha hb hy' (Eventually.of_forall hd) hv).1 i S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
