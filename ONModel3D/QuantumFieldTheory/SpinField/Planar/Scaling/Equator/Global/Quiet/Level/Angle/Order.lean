module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Chart
public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceShift

/-! An ordered word splits into its leading factor, an interval containing
it, and a translated ordered tail. Empty supports and empty tails are
allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (shiftWord shift_support timeVec_zero wordLaplace wordLaplace_shift
  pointLaplace damping totalTail)

variable {m : ℕ}

private theorem lower_time {r : ℝ} {K : Set (Point 2)} (hK : IsCompact K)
    (h : ∀ x ∈ K, r < x 0) : ∃ s > r, ∀ x ∈ K, s < x 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨r+1,lt_add_one _,fun _ hx => hx.elim⟩
  obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hn (continuous_apply 0).continuousOn
  obtain ⟨s,hs,hs'⟩ := exists_between (h x hx)
  exact ⟨s,hs,fun _ hy => hs'.trans_le (hm hy)⟩

theorem ordered_gap (u : OrderedTest (m+1)) :
    ∃ (s : ℝ) (D : HeatGap s), D.Inside (u.f 0) ∧
      ∀ (i : Fin m) x, x ∈ tsupport ⇑(u.f i.succ) → s < x 0 := by
  let K := insert (0 : Point 2) (tsupport ⇑(u.f 0))
  let J := ⋃ i : Fin m, tsupport ⇑(u.f i.succ)
  have hK : IsCompact K := (u.compact 0).isCompact.insert _
  have hJ : IsCompact J := isCompact_iUnion fun i => (u.compact i.succ).isCompact
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn ⟨0,mem_insert _ _⟩ (continuous_apply 0).continuousOn
  have hx₀ : 0 ≤ x 0 := hmax (show (0 : Point 2) ∈ K from mem_insert _ _)
  have hsep : ∀ y ∈ J, x 0 < y 0 := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rcases hx with rfl | hx
    · exact u.positive i.succ y hi
    · exact u.ordered 0 i.succ (Fin.succ_pos _) x hx y hi
  obtain ⟨s,hs,hu⟩ := lower_time hJ hsep
  obtain ⟨b,hb,hb'⟩ := exists_between hs
  obtain ⟨a,ha,ha'⟩ := lower_time (u.compact 0) (u.positive 0)
  refine ⟨s,⟨min a b,b,lt_min ha (hx₀.trans_lt hb),min_le_right _ _,hb'⟩,fun y hy => ?_,
    fun i y hy => hu _ (mem_iUnion.mpr ⟨i,hy⟩)⟩
  exact ⟨(min_le_left a b).trans_lt (ha' y hy),
    lt_of_le_of_lt (hmax (show y ∈ K from mem_insert_of_mem _ hy)) hb⟩

/-- Move the tail backwards by the available heat gap. -/
theorem ordered_split (u : OrderedTest (m+1)) :
    ∃ (s : ℝ) (D : HeatGap s) (hs : 0 ≤ s) (v : OrderedTest m),
      D.Inside (u.f 0) ∧ ∀ i, u.f i.succ = (shiftWord hs v).f i := by
  obtain ⟨s,D,hD,hu⟩ := ordered_gap u
  let v : OrderedTest m := {
    f := fun i => UniqueCFT.GNS.shift (timeShiftVec 2 (-s)) (u.f i.succ)
    compact := fun i => (u.compact i.succ).comp_homeomorph (Homeomorph.subRight _)
    positive := fun i x hx => by
      have h := hu i _ ((shift_support _ _ _).mp hx)
      rw [Pi.sub_apply,timeVec_zero] at h
      linarith only [h]
    ordered := fun i j hij x hx y hy => by
      have h := u.ordered i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
        _ ((shift_support _ _ _).mp hx) _ ((shift_support _ _ _).mp hy)
      rw [Pi.sub_apply,Pi.sub_apply] at h
      exact (sub_lt_sub_iff_right _).mp h }
  have hs := (D.left.le.trans D.ordered).trans D.right.le
  refine ⟨s,D,hs,v,hD,fun i => SchwartzMap.ext fun x => ?_⟩
  change u.f i.succ x = u.f i.succ (x - timeShiftVec 2 s - timeShiftVec 2 (-s))
  rw [show timeShiftVec 2 (-s) = -timeShiftVec 2 s by ext; simp [timeShiftVec]; split <;> simp,sub_neg_eq_add,
    sub_add_cancel]

theorem ordered_laplace (u : OrderedTest (m+1)) {s : ℝ} (hs : 0 ≤ s) (v : OrderedTest m)
    (h : ∀ i, u.f i.succ = (shiftWord hs v).f i) (p : Config 2 (m+1)) :
    wordLaplace u p = pointLaplace (u.f 0) (p 0) *
      (damping s (totalTail (Fin.tail p)) * wordLaplace v (Fin.tail p)) := by
  rw [← wordLaplace_shift hs,wordLaplace,Fin.prod_univ_succ]
  simp only [h,wordLaplace,Fin.tail]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
