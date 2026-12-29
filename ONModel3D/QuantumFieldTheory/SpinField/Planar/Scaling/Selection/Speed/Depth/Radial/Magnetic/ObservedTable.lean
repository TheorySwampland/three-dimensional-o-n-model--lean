module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Alphabet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Window

/-! The moving report reads the actual weighted table at zero order and at its comparison endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.ObservedTable

open Filter Asymptotics Reference Meet Chain.Scale
open Meet.Clipping Meet.Reading Meet.Detection Meet.Posterior Meet.Resolvent Meet.Trajectory
open scoped Classical Chain.Scale.Nearby

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}

/-- One finite visibility prefix per word and uniform control of its weighted moment costs. -/
def Control {ι : Type*} (l : Filter ι) (a : ι → ℝ) {z : ι → ℤ → Letters A}
    (Z₀ : ∀ s i, Reading.Sample B (z s i)) (Λ : Reading.Exhaustion)
    (z' : ι → ℤ → Letters A) (c : Letter.Pattern A → ℝ) : Prop :=
  ∃ w : ℕ → ℕ → ℝ, Reports l a (reports Λ Z₀ z') w ∧
    ∃ N : Letter.Pattern A → ℕ, (∀ x, x.1 ⊆ Λ.box (N x)) ∧
      ∀ k : ℕ, ∃ D ≥ (0 : ℝ), ∀ x, c x * (∑ n ∈ Finset.range (N x), |w k n| ^ k) ≤ D

variable {X : Type} {V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Detector A X} {L : Layer.Word.Transform V (E →L[ℝ] ℝ)} {S : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {Λ : Reading.Exhaustion}

section

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {t : Base ι V (E →L[ℝ] ℝ)}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {z : ι → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}

theorem origin (h : Layer.Word.Approach l n t Z₀ S L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (c : Letter.Pattern A → ℝ) (hc : ∀ x, 0 < c x)
    (hread : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) (hc' : ∀ x, c x ≤ 1) (s : ι) :
    Path.origin (Report.raw (Alphabet.read B c hc hread) t r s) =
      Nearby.table c hc hc' (z s 0) := by
  rw [Report.origin_raw _ hs.zero, h.law]
  exact Alphabet.read_law B c hc hread hc' (Z₀ s 0)

theorem bounded (h : Layer.Word.Approach l n t Z₀ S L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (c : Letter.Pattern A → ℝ) (hc : ∀ x, 0 < c x)
    (hread : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) :
    BoundedCoeff l (Report.raw (Alphabet.read B c hc hread) t r) :=
  Report.bounded (Alphabet.read B c hc hread) h.bound hs.growth

end

variable {l : Filter ℕ} {n : ℕ → ℕ} {t : Base ℕ V (E →L[ℝ] ℝ)}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {z z' : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {a : ℕ → ℝ} {y : ℕ → X}

/-- Comparing the report at the true detector displacement recovers the
weighted target table with arbitrarily high order of accuracy. -/
theorem compare (h : Layer.Word.Approach l n t Z₀ S L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (ha : PositiveScale l a) (hn : Large l a n) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hx : ∀ᶠ s in l, y s = D.read (z' s 0) - D.read (z s 0))
    (hv : Layer.Comparison l a Z₀ Λ t z')
    (c : Letter.Pattern A → ℝ) (hc : ∀ x, 0 < c x)
    (hread : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) (hc' : ∀ x, c x ≤ 1)
    (hcontrol : Control l a Z₀ Λ z' c) :
    Path.Move.Agree l a
      (Path.Move.values (Report.raw (Alphabet.read B c hc hread) t r) (fun _ => y))
      (fun _ s => Nearby.table c hc hc' (z' s 0)) := by
  obtain ⟨v, d, C, H, hr, hi, ht⟩ := hv
  obtain ⟨w, hw, N, hN, hcw⟩ := hcontrol
  let M := Alphabet.read B c hc hread
  have htarget (k : ℕ) :
      (fun s => M (corrected t.law H s 0) - Nearby.table c hc hc' (z' s 0)) =O[l] fun s => a s ^ k := by
    obtain ⟨K, hK, hb⟩ := Clip.bias ha hw H hN hc hcw k
    refine IsBigO.of_bound K ?_
    filter_upwards [hb, ha.pos] with s hs hpos
    rw [Real.norm_of_nonneg (pow_nonneg hpos.le k)]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hK (pow_nonneg hpos.le k))).mpr fun x => ?_
    change ‖Alphabet.read B c hc hread (corrected t.law H s 0) x -
      Nearby.table c hc hc' (z' s 0) x‖ ≤ _
    rw [Alphabet.read_apply, Nearby.table_apply, ← mul_sub, Real.norm_eq_abs, h.law]
    exact hs x
  exact (Report.compare M h hs ha hn hy hx ⟨v,d,C,H,hr,hi,ht⟩ H htarget).2.2

open Layer (displacement restartDisplacement)

variable {w J : ℕ → ℝ} {m : ℕ}

/-- The same weighted table reads the next visit when evaluated at the actual displacement. -/
theorem restart (h : Layer.Word.Approach l n t Z₀ S L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hw : PositiveScale l w) (hm : 0 < m)
    (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s)
    (hd : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s ^ N)
    (hv : Layer.Comparison l (scale (restartDisplacement D z) w m) Z₀ Λ t (fun s => z (s+1)))
    (c : Letter.Pattern A → ℝ) (hc : ∀ x, 0 < c x)
    (hread : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) (hc' : ∀ x, c x ≤ 1)
    (hcontrol : Control l (scale (restartDisplacement D z) w m) Z₀ Λ (fun s => z (s+1)) c) :
    let raw := Report.raw (Alphabet.read B c hc hread) t r
    Path.Move.Agree l (scale (displacement D z) w m)
      (Path.Move.values raw (fun _ => displacement D z)) (fun _ s => Path.origin (raw (s+1))) := by
  have he (N : ℕ) : (fun s => restartDisplacement D z s - displacement D z s) =O[l]
      fun s => w s ^ N := by
    refine (hr N).congr_left fun s => ?_
    rw [restartDisplacement, displacement, sub_sub_sub_cancel_right]
  have hu := Path.Move.restart_bound hd he
  obtain ⟨ha, hb, hy⟩ := Layer.Word.room hw hm hJ hj hn (hu.trans_tendsto hw.zero)
  have h₀ := compare h hs ha hb hy (Eventually.of_forall fun _ => rfl) hv c hc hread hc' hcontrol
  have h₁ := Path.Move.restart (bounded h hs c hc hread) hw hm hd he h₀
  exact h₁.trans (Path.Move.Agree.eq fun _ => Eventually.of_forall fun s =>
    (origin h hs c hc hread hc' (s+1)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.ObservedTable
end
