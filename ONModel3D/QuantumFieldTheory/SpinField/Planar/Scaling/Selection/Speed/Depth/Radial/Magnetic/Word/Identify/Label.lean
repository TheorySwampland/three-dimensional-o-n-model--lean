module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fine

/-! Every sufficiently separated configuration gives a legal graph in
the reference period. Its magnetic legs have a common unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify

open Filter Network
open QFTInfra.Foundation (Point Config radius)
open Critical (Spacing)
open scoped Topology

variable {κ : Type*} (F : Flow.Frame κ) {n : ℕ} {x : Config 2 n}

def Distant (x : Config 2 n) : Prop :=
  Pairwise fun i j => |F.protect| + |F.protect| < radius (x i - x j)

theorem injective (hx : Distant F x) : Function.Injective x := by
  intro i j h
  by_contra hij
  have he : |F.protect| + |F.protect| < radius (x i - x j) := hx hij
  rw [h,sub_self,show radius (0 : Point 2) = 0 by simp [radius]] at he
  exact he.not_ge (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem window (n : ℕ) : ∃ x : Config 2 n, Function.Injective x ∧ ∀ᶠ y in 𝓝 x, Distant F y := by
  let z : Config 2 n := fun i _ => i.val
  have hi : Function.Injective z := by
    intro i j h
    have he : (i.val : ℝ) = j.val := congrFun h 0
    exact Fin.ext (Nat.cast_injective he)
  have h : ∀ᶠ t : ℝ in atTop, Distant F (t • z) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have ht := (tendsto_id (x := (atTop : Filter ℝ))).atTop_mul_const
      (Stress.Geometry.radius_pos (sub_ne_zero.mpr (hi.ne he)))
    filter_upwards [eventually_ge_atTop 0,ht.eventually_gt_atTop (|F.protect| + |F.protect|)]
      with t ht' hx _
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,Stress.Geometry.radius_smul ht']
    exact hx
  obtain ⟨t,ht⟩ := h.exists
  refine ⟨_,injective F ht,eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => (h he).elim
  have hc : Continuous (fun y : Config 2 n => radius (y i - y j)) :=
    Stress.Geometry.continuous_radius.comp ((continuous_apply i).sub (continuous_apply j))
  exact ((hc.tendsto _).eventually (lt_mem_nhds (ht he))).mono fun _ hy _ => hy

def points (l : Fin n → Fin 2) (x : Config 2 n) : Flow.Family :=
  ⟨n,fun i => Sum.inl (x i,⟨1,one_pos⟩,l i)⟩

theorem legal (l : Fin n → Fin 2) (hx : Distant F x) :
    Flow.Legal F.protect F.ratio.val (points l x).2 := by
  intro i j hij
  left
  change F.protect * 1 + F.protect * 1 < radius (x i - x j)
  simpa only [mul_one] using
    (add_le_add (le_abs_self F.protect) (le_abs_self F.protect)).trans_lt (hx hij)

def unit (l : Fin n → Fin 2) (x : Config 2 n) : Spacing :=
  Flow.step F.period F.period_pos (-Flow.period F.ratio.val F.period (points l x))

theorem tuned (p : ℤ) : F.period ^ F.octave (F.period ^ p) = F.period ^ p := by
  have h : Real.logb F.period (F.period ^ p) = p := by
    rw [← Real.rpow_intCast,Real.logb_rpow F.period_pos F.period_gt.ne']
  rw [Flow.Frame.octave,h,Int.floor_intCast]

/-- One table coordinate for the correlation of a finite separated word. -/
def label (l : Fin n → Fin 2) (hn : n ≠ 0) (hx : Distant F x) : F.Tone := by
  refine ⟨⟨Flow.shrink F.ratio.val F.period F.period_pos (points l x),
    (Flow.legal_scale (unit F l x) _).mpr (legal F l hx),
    Flow.shrink_breadth F.ratio_ge F.period_gt (w := points l x) hn⟩,?_⟩
  intro i
  change F.period ^ F.octave ((unit F l x).val * 1) = (unit F l x).val * 1
  rw [mul_one]
  exact tuned F _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify
end
