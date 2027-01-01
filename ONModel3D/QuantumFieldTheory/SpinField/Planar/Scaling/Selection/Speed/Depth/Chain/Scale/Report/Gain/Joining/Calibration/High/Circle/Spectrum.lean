module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Eliminate

/-! A repeated eigenvalue may be listed once for each basis vector.
This choice also covers an empty low space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_append kill_map)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem remove_eigen {T : X →L[ℝ] X} {x : X} {c : ℝ} (he : T x = c • x)
    {l : List ℝ} (hc : c ∈ l) : remove T l x = 0 := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rw [remove_cons,he,← sub_smul,map_smul]
    rcases List.mem_cons.mp hc with h|h
    · rw [h,sub_self,zero_smul]
    · rw [ih h,smul_zero]

theorem remove_spectrum {ι : Type} [Fintype ι] (T : X →L[ℝ] X)
    (b : Module.Basis ι ℝ X) (v : ι → ℝ) (C : ℝ)
    (he : ∀ i, T (b i) = v i • b i) (hv : ∀ i, C ≤ v i) :
    ∃ l : List ℝ, (∀ c ∈ l, C ≤ c) ∧ remove T l = 0 := by
  classical
  let t : List ι := Finset.univ.toList
  refine ⟨t.map v,?_,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact hv i
  have hs : (remove T (t.map v)).toLinearMap = 0 := by
    refine b.ext fun i => ?_
    exact remove_eigen (he i) (List.mem_map.mpr ⟨i,by simp [t],rfl⟩)
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
