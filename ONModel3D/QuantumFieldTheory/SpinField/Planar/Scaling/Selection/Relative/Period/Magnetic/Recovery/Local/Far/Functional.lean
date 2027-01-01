module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Rows


/-! The full jet insertion is continuous and linear in the second argument. This keeps the series in the bounded dual until its exterior reading is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far

open MeasureTheory Network Network.Flow Module
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Flow.Slot (Mass)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ} {a : Spacing}
    {S : Set (Point 2)} (h : Window F u u 1 S a)
    (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (V : Values n (Mass F u))

def coreMap (σ : Fin (1+1) → Index n) : Mass F u →L[ℝ] Mass F u :=
  (h.product η hA hu).toContinuousLinearMap (Fin.cons (V (σ 0)) (fun _ => 0)) (Fin.succ 0)

theorem coreMap_apply (σ : Fin (1+1) → Index n) (x : Values n (Mass F u)) :
    coreMap h η hA hu V σ (x (σ (Fin.succ 0))) =
      h.insert η hA hu (fun i =>
        (Fin.cons V (fun _ => x) : Fin (1+1) → Values n (Mass F u)) i (σ i)) := by
  rw [coreMap,ContinuousMultilinearMap.toContinuousLinearMap_apply,h.product_apply]
  refine congrArg _ (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
  | succ i =>
    rw [Subsingleton.elim i 0,Function.update_self]
    rfl

def columnMap : Values n (Mass F u) →L[ℝ] Values n (Mass F u) :=
  ContinuousLinearMap.pi fun i => ∑ σ : Fin (1+1) → Index n, component i (factor σ) •
    (coreMap h η hA hu V σ).comp (ContinuousLinearMap.proj (σ (Fin.succ 0)))

theorem columnMap_apply (x : Values n (Mass F u)) :
    columnMap h η hA hu V x = h.column η hA hu V (fun _ => x) := by
  funext i
  simp only [columnMap,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,coreMap_apply,
    Window.column,multiply]

variable (t : Values n (Table.Map (Flow.Slot.Local F u))) (L : Dual ℝ (Jet ℂ n))

def functional : Values n (Mass F u) →L[ℝ] ℝ :=
  (Radial.observe t L).comp (columnMap h η hA hu V)

theorem functional_apply (x : Values n (Mass F u)) :
    functional h η hA hu V t L x = L (read (h.column η hA hu V (fun _ => x)) t) := by
  rw [functional,ContinuousLinearMap.comp_apply,columnMap_apply,Radial.observe_eq]

theorem functional_eq (x : Values n (Mass F u)) (f : Point 2 → ℝ)
    (he : ∀ y : S, (a.val^3)⁻¹ * L (read (h.atPoint η hA hu V (fun _ => x) y) t) = f y.val) :
    IntegrableOn f S ∧ functional h η hA hu V t L x = ∫ y in S, f y := by
  rw [functional_apply]
  exact h.read_column η hA hu V _ t L f he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far
end
