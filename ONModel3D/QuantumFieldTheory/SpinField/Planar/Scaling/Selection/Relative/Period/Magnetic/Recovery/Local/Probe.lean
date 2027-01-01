module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Replace


/-! Read one distinguished letter linearly in a common packed chamber. The observable vanishes off the finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open Network Network.Flow Module Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Classical Topology

variable {κ A : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n k : ℕ} [Fintype A]
    (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (hu₀ : 0 < u)
    (U : Values n (A → Mass F u)) (w : Letter.Pattern A)
    (t : Values n (Table.Map (Flow.Slot.Local F u))) (L : Dual ℝ (Jet ℂ n))


namespace Probe

variable (B : Layout F u u k) (c : Fin k → A) (i : Fin k)

def row (σ : Fin k → Index n) : Values n (A → Mass F u) →L[ℝ] Mass F u :=
  ((B.product η hA hu).toContinuousLinearMap (fun l => U (σ l) (c l)) i).comp
    ((ContinuousLinearMap.proj (c i) : (A → Mass F u) →L[ℝ] Mass F u).comp
      (ContinuousLinearMap.proj (σ i)))

def vary : Values n (A → Mass F u) →L[ℝ] Values n (Mass F u) :=
  ContinuousLinearMap.pi fun j => ∑ σ : Fin k → Index n, component j (factor σ) •
    row η hA hu U B c i σ

omit [Fintype A] in
theorem vary_apply (D : Values n (A → Mass F u)) :
    vary η hA hu U B c i D =
      multiply n (B.product η hA hu)
        (Function.update (fun l => letter U (c l)) i (letter D (c i))) := by
  funext j
  simp only [vary,row,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply,multiply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ • ·) (congrArg _ (funext fun l => ?_))
  by_cases h : l = i <;> simp [h,letter]

def labels (w : Letter.Pattern A) (i : Fin w.1.card) := w.2 (w.1.equivFin.symm i)

def occupied (i : Fin w.1.card) : Values n (A → Mass F u) →L[ℝ] ℝ :=
  (Radial.observe t L).comp (vary η hA hu U ((chamber F hu₀ w.1 0).layout hu) (labels w) i)

omit [Fintype A] in
theorem occupied_apply (i : Fin w.1.card) (D : Values n (A → Mass F u)) :
    occupied η hA hu hu₀ U w t L i D =
      L (read (multiply n (((chamber F hu₀ w.1 0).layout hu).product η hA hu)
        (Function.update (fun l => letter U (labels w l)) i (letter D (labels w i)))) t) := by
  rw [occupied,ContinuousLinearMap.comp_apply,vary_apply,Radial.observe_eq]

end Probe

def insertion (i : Site) : Values n (A → Mass F u) →L[ℝ] ℝ :=
  if hi : i ∈ w.1 then Probe.occupied η hA hu hu₀ U w t L (w.1.equivFin ⟨i,hi⟩) else 0

omit [Fintype A] in
theorem insertion_mem {i : Site} (hi : i ∈ w.1) :
    insertion η hA hu hu₀ U w t L i =
      Probe.occupied η hA hu hu₀ U w t L (w.1.equivFin ⟨i,hi⟩) := dite_eq_left hi

omit [Fintype A] in
theorem insertion_out {i : Site} (hi : i ∉ w.1) :
    insertion η hA hu hu₀ U w t L i = 0 := dite_eq_right hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
