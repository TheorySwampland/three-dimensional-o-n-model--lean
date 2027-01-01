module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Multiply


/-! A detector row is a real scalar combination of a finite
number of exterior table readings. No norm on the jet algebra is
needed for the range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open UniqueCFT.Rigidity.Arc (Jet)
open Power (diagonal shift pure)
open Module Finset
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {q : Jet ℂ n} {t : ℝ}


open Network
variable {Ω : Type} [MeasurableSpace Ω]

local notation "J" => Jet ℂ n
local notation "Y" => Values n (N Ω)

def observe (f : Values n (Table.Map Ω)) (P : Dual ℝ J) : Y →L[ℝ] ℝ :=
  ∑ j, ∑ i, P (basis n j * basis n i) •
    ((N.eval Ω).flip (f j)).comp (ContinuousLinearMap.proj i)

theorem observe_eq (f : Values n (Table.Map Ω)) (P : Dual ℝ J) (x : Y) :
    observe f P x = P (Local.read x f) := by
  simp only [observe,read_eq,_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem observe_atom (f : Values n (Table.Map Ω)) (P : Dual ℝ J) (b : J) (x : N Ω) :
    observe f P (pure b x) = P ((∑ j, N.eval _ x (f j) • basis n j) * b) := by
  rw [observe_eq]
  exact congrArg P (pair_pure (fun j => (N.eval Ω).flip (f j)) b x)

theorem observe_test (f : Values n (Table.Map Ω)) (P : Dual ℝ J) :
    observe f P ∈ tests Ω n := by
  intro b
  refine ⟨∑ j, P (basis n j * b) • f j,fun x => ?_⟩
  rw [observe_atom]
  simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable {κ : Type} [Fintype κ]

def rows (f : κ → Values n (Table.Map Ω)) (P : Dual ℝ (κ → J)) : Y →L[ℝ] ℝ :=
  ∑ i, observe (f i) (P.comp (LinearMap.single ℝ (fun _ : κ => J) i))

theorem rows_eq (f : κ → Values n (Table.Map Ω)) (P : Dual ℝ (κ → J)) (x : Y) :
    rows f P x = P (fun i => Local.read x (f i)) := by
  rw [rows,_root_.sum_apply]
  simp only [observe_eq,LinearMap.comp_apply]
  rw [← map_sum]
  refine congrArg P (funext fun i => ?_)
  simp [Finset.sum_apply,Pi.single_apply]

theorem rows_test (f : κ → Values n (Table.Map Ω)) (P : Dual ℝ (κ → J)) :
    rows f P ∈ tests Ω n :=
  (tests Ω n).sum_mem fun _ _ => observe_test _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
