module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pull

/-! For a fixed tolerance, local approximation supplies a finite
list of physical vectors covering all positive readings. This allows the
reading to vary with additional indices in any finer ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Wall (Observable)
open Positive.Cross (Frame wave)
open TopologicalSpace (SeparableSpace IsSeparable denseSeq denseRange_denseSeq)

variable {ι κ : Type*} {l : Filter ι} {m : Ultrafilter κ} {f : κ → ι} {P : Fiber}
    {C : Frame P l} {p r N : ι → ℕ} {U ε : ℝ}

theorem RegularHeat.separable [CompleteSpace P.E] (h : RegularHeat P) :
    SeparableSpace P.E := by
  have hd : Dense (P.heat.range : Set P.E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [Submodule.mem_bot]
    by_contra hn
    have he := hx (P.heat x) ⟨x,rfl⟩
    rw [real_inner_comm] at he
    exact (h.positive x hn).ne' he
  have hs (n : ℕ) : IsSeparable (closure (P.heat '' Metric.closedBall 0 (n:ℝ))) :=
    (h.compact.isCompact_closure_image_closedBall _).isSeparable
  apply hd.isSeparable_iff.mp
  refine (IsSeparable.iUnion hs).mono ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_ge ‖x‖
  exact Set.mem_iUnion.mpr ⟨n,subset_closure ⟨x,by simpa using hn,rfl⟩⟩

def PositiveProbe (r : ℕ) (U : ℝ) (W : Observable) : Prop :=
  DependsOn W (box r : Set Site) ∧ (∀ σ, 0 ≤ W σ) ∧ prediction W r ≤ U

theorem Local.finite [SeparableSpace P.E] (h : Local C r p)
    (hn : Tendsto N l atTop) (hu : 0 < U) (he : 0 < ε) :
    ∃ n : ℕ, ∀ᶠ i in l, ∀ W, PositiveProbe (r i) U W →
      ∃ j ≤ n, dist (wave (p i) W) (C.lift i (denseSeq P.E j)) ≤ ε := by
  classical
  let Bad (i : ι) (n : ℕ) := ∃ W, PositiveProbe (r i) U W ∧
    ∀ j ≤ n, ε < dist (wave (p i) W) (C.lift i (denseSeq P.E j))
  let height (i : ι) := Nat.findGreatest (Bad i) (N i)
  let X (i : ι) := if g : Bad i (height i) then g.choose else 0
  have hx (i) : PositiveProbe (r i) U (X i) := by
    unfold X
    split
    · rename_i g
      exact g.choose_spec.1
    exact ⟨fun _ _ _ => rfl,fun _ => le_rfl,(empty_price hu _).2.2⟩
  obtain ⟨z,hz⟩ := h X _ hu (.of_forall hx) _ (half_pos he)
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq P.E) z _ (half_pos he)
  rw [dist_eq_norm] at hj
  refine ⟨j,?_⟩
  filter_upwards [hn.eventually_ge_atTop j,hz,(C.norm _).eventually_le_const hj]
    with i hi h₁ h₂ W hw
  by_contra! hb
  have ht : Bad i j := ⟨W,hw,hb⟩
  have hg : Bad i (height i) := Nat.findGreatest_spec hi ht
  have h' : ε < dist (wave (p i) (X i)) (C.lift i (denseSeq P.E j)) := by
    rw [show X i = hg.choose from dite_eq_left hg]
    exact hg.choose_spec.2 j (Nat.le_findGreatest hi ht)
  rw [map_sub,← dist_eq_norm] at h₂
  exact h'.not_ge ((dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε)))

theorem Local.pullback [CompleteSpace P.E] (h : Local C r p) (hh : RegularHeat P)
    (hn : Tendsto N l atTop) (hf : Tendsto f (m : Filter κ) l) :
    Local (pull C hf) (r ∘ f) (p ∘ f) := by
  let : SeparableSpace P.E := hh.separable
  intro W U hU hw ε he
  obtain ⟨n,hk⟩ := h.finite hn hU he
  have hv : ∀ᶠ i in m, ∃ j ∈ Set.Iic n,
      dist (wave (p (f i)) (W i)) (C.lift (f i) (denseSeq P.E j)) ≤ ε := by
    filter_upwards [hw,hf.eventually hk] with i hi hj
    exact hj _ hi
  obtain ⟨j,_,hj⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic n)).mp hv
  exact ⟨denseSeq P.E j,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
