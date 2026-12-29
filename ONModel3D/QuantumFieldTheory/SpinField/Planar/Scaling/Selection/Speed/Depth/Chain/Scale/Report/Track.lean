module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance

/-! Every logarithmic subwindow stays on the same physical chain.
Both axes use their own actual letter laws at all times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Filter Reference
open Residue.Sheet (Point)
open Meet (PositiveScale window)
open scoped Topology

variable {l f : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {u : Letters A} {p q : ℕ → ℤ → Letters A}

abbrev sites (l : Filter ℕ) (w : ℕ → ℝ) (C : ℝ) :=
  comap (fun h : Point (fun n => C * window w n) => h.1) l

/-- All fixed finite marginals converge even for moving centers.
The same letter update is valid over every such comparison. -/
structure Track (l : Filter ℕ) (w : ℕ → ℝ) (K : Channel b A)
    (u : Letters A) (q : ℕ → ℤ → Letters A) (κ : ℝ) : Prop where
  floor : ∀ n j, Lower (q n j) κ
  limit : ∀ C B x, Tendsto (fun i => entries (q i.1 i.2.val) B x)
    (sites l w C) (𝓝 (entries u B x))
  push : ∀ C, ∀ᶠ i in sites l w C, K.push (q i.1 i.2.val) = q i.1 (i.2.val + 1)

theorem Track.small (hp : Track l w K u p κ) (hq : Track l w K u q κ)
    (hu : ∀ B x, 0 < entries u B x) {k a : ℕ} (hk : 0 < k) (ha : 0 < a) :
    Small l w (fun n j => distance k a (p n j) (q n j)) := by
  intro C ε hε
  have ht := distance_zero (p := fun i : Point (fun n => C * window w n) => p i.1 i.2.val)
    (q := fun i => q i.1 i.2.val) hk ha hu (hp.limit C) (hq.limit C)
  filter_upwards [eventually_comap.mp (ht.eventually_le_const hε)] with n hn j hj
  exact hn ⟨n,j,hj⟩ rfl

theorem fixed {v : ℕ → Letters A} (hv : ∀ n, Lower (v n) κ)
    (hlim : ∀ B x, Tendsto (fun n => entries (v n) B x) l (𝓝 (entries u B x)))
    (hK : ∀ᶠ n in l, K.push (v n) = v n) :
    Track l w K u (fun n _ => v n) κ :=
  ⟨fun n _ => hv n, fun _ B x => (hlim B x).comp tendsto_comap,
    fun _ => tendsto_comap.eventually hK⟩

variable {v : ℕ → Letters A}

def layers (v : ℕ → Letters A) (n : ℕ) (j : ℤ) := v (move j n)

theorem moving (hw : PositiveScale f w) (hr : Reserve f w) (hl : l ≤ f)
    (hv : ∀ n, Lower (v n) κ)
    (hlim : ∀ B x, Tendsto (fun n => entries (v n) B x) f (𝓝 (entries u B x)))
    (hK : ∀ᶠ n in f, K.push (v n) = v (n+1)) (h : ℕ) :
    Track l w K u (fun n => layers v (n+h)) κ := by
  have hall (C : ℝ) (P : ℕ → Prop) (hp : ∀ᶠ n in f, P n) :
      ∀ᶠ i in sites l w C, P (move i.2.val (i.1+h)) ∧ i.2.val.natAbs < i.1 := by
    apply eventually_comap.mpr
    filter_upwards [(hr.contains hw hp (C+h)).filter_mono hl,hw.large.filter_mono hl]
      with n hn hn' i hi
    subst n
    have hj : (i.2.val.natAbs:ℝ) + h < reach P i.1 := by
      rw [add_mul] at hn
      exact lt_of_le_of_lt (add_le_add i.2.property
        (le_mul_of_one_le_right (Nat.cast_nonneg h) hn')) hn
    have hk : i.2.val.natAbs + h < reach P i.1 := by exact_mod_cast hj
    have hs : Nat.dist i.1 (move i.2.val (i.1+h)) ≤ i.2.val.natAbs + h := by
      unfold Nat.dist move
      omega
    exact ⟨inside (hs.trans_lt hk),
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hk.trans_le (reach_le_index _ _))⟩
  refine ⟨fun _ _ => hv _,?_,?_⟩
  · intro C B x
    have hx : Tendsto (fun i => move i.2.val (i.1+h)) (sites l w C) f := by
      apply tendsto_iff_eventually.mpr
      intro P hp
      exact (hall C P hp).mono fun _ h' => h'.1
    exact (hlim B x).comp hx
  intro C
  filter_upwards [hall C _ hK] with i hi
  simp only [layers,hi.1]
  congr 1
  have := hi.2
  unfold move
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end
