module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Mixed

/-! The one-ended lower bound from xy-threshold/separation.md (11).
Compare a cluster value along any escaping sinks to an average along
the same shells for all the finite modifications. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]

structure Localized (G : Site → ℝ) (K : Site → Site → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  sharp : ∀ b, Sharp G K 0 b
  bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, |K x y - G (y-x)| ≤ A * G x * G y

theorem bounded_limit {ι : Type} (U : Ultrafilter ι) {f : ι → ℝ} {C : ℝ}
    (h : ∀ᶠ i in U, 0 ≤ f i ∧ f i ≤ C) :
    ∃ a : ℝ, Tendsto f U (𝓝 a) := by
  obtain ⟨a,_,ha⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_Icc (a := 0) (b := C)) (U.map f) h
  exact ⟨a,ha⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K : Site → Site → ℝ}

theorem Localized.column (hν : IsFreeBoundaryState β ν)
    (h : Localized (twoPoint ν) K) (U : Ultrafilter Site) (hu : (U : Filter Site) ≤ cofinite) :
    ∃ (C : ℝ) (r : Site → ℝ), Column (twoPoint ν) (relative (twoPoint ν) K) r C ∧
      ∀ x, Tendsto (relative (twoPoint ν) K x) U (𝓝 (r x)) := by
  let G := twoPoint ν
  let k := relative G K
  have hg : ∀ x, 0 < G x := twoPoint_pos hν
  have hb : ∀ x, G x ≤ 1 := fun x =>
    (le_abs_self _).trans (abs_spinTwoPoint_le_one ν x)
  obtain ⟨A,hA,ha⟩ := h.bound
  have hne (x y : Site) : 0 ≤ k x y := div_nonneg (h.nonneg x y) (hg y).le
  have close (x y : Site) : |k x y - G (y-x)/G y| ≤ A * G x := by
    rw [show k x y = K x y / G y from rfl,← sub_div,abs_div,abs_of_pos (hg y),
      div_le_iff₀ (hg y)]
    exact ha x y
  have hi (x : Site) : Tendsto (fun y => G (y-x)/G y) U (𝓝 1) := by
    simpa only [sub_eq_add_neg] using (shift hν (-x)).mono_left hu
  have hf (x : Site) : ∃ a, Tendsto (k x) U (𝓝 a) := by
    refine bounded_limit U (C := 2 + A * G x) ?_
    filter_upwards [(hi x).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with y hy
    change G (y-x) / G y < 2 at hy
    exact ⟨hne _ _,by linarith only [hy,(abs_le.mp (close x y)).2]⟩
  choose r hr using hf
  have hc (x : Site) : |r x - 1| ≤ A * G x :=
    le_of_tendsto ((hr x).sub (hi x)).abs (Eventually.of_forall (close x))
  have up (x : Site) : A * G x ≤ A := mul_le_of_le_one_right hA (hb x)
  refine ⟨A+1,r,⟨hg,hb,spinTwoPoint_neg (state_of_free hν).stationary,
    remote_zero hν,shift hν,by positivity,hne,?_,?_,?_,?_⟩,hr⟩
  · intro y
    have hl := (abs_le.mp (close 0 y)).2
    rw [sub_zero,div_self (hg _).ne'] at hl
    change k 0 y ≤ _
    linarith only [hl,up 0]
  · intro x
    refine ⟨ge_of_tendsto (hr x) (Eventually.of_forall (hne x)),?_⟩
    linarith only [(abs_le.mp (hc x)).2,up x]
  · intro x
    exact (hc x).trans (mul_le_mul_of_nonneg_right (by linarith) (hg x).le)
  · intro x y
    change k x y ≤ G (y-x) / G y + (A+1) * G x
    linarith only [(abs_le.mp (close x y)).2,hg x]

theorem Localized.lower (hν : IsFreeBoundaryState β ν) (h : Localized (twoPoint ν) K)
    (S : Shells (twoPoint ν)) (U : Ultrafilter Site) (hu : (U : Filter Site) ≤ cofinite)
    (V : Ultrafilter ℕ) (hv : (V : Filter ℕ) ≤ atTop) :
    let f := relative (twoPoint ν) K 0
    ∃ a d : ℝ, Tendsto f U (𝓝 a) ∧ Tendsto (fun n => S.avg n f) V (𝓝 d) ∧ d ≤ a := by
  obtain ⟨C,r,hc,hr⟩ := h.column hν U hu
  let k := relative (twoPoint ν) K
  have hp : Positive (energy k r) :=
    positive_limit (p := (U : Filter Site)) (R := fun b z => k z b)
      (fun b => positive_column S.pos h.nonneg b (h.sharp b)) hr
  have hb (n : ℕ) : 0 ≤ S.avg n (k 0) ∧ S.avg n (k 0) ≤ C :=
    ⟨(S.constant n 0).symm.le.trans ((S.finite n).mono (hc.nonneg 0)),
      S.upper n fun x _ => hc.row x⟩
  obtain ⟨d,hd⟩ := bounded_limit V (Eventually.of_forall hb)
  exact ⟨r 0,d,hr 0,hd,hc.lower S hv hp hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
