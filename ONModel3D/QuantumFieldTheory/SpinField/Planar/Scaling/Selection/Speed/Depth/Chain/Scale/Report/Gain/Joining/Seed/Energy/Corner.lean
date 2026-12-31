module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Edge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving the three far faces in succession gives the difference of
consecutive true corner readings. The spin subtraction cancels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Real (exp)
open Finset Function
open Angle (TruncatesAt)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Reflect.Trial (rungAt rungAt_eq)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N n t k m R : ℕ} {P : Sensor A 0 L}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {C H d κ δ X : ℝ} {v b : Site} {j : Fin 3}

def Upper (v : Site) (R : ℕ) (j : Fin 3) := v j + (R:ℤ)

theorem finite_cut (h : Reported ν p P κ δ) (v b : Site) (k : ℕ) :
    MemLp (boxCut (N := N) P v b) k μ := by
  let r := ∑ i, ((v i).natAbs + (b i).natAbs)
  have hr (i) : -(r:ℤ) ≤ v i ∧ b i ≤ r := by
    have : (v i).natAbs + (b i).natAbs ≤ r :=
      single_le_sum (f := fun i => (v i).natAbs+(b i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have ht := local_cut h.positive h.floor h.one hr
  have hm : Measurable (boxCut (N := N) P v b) :=
    measurable_from_prod_countable_right fun x => ht.measurable (Carrier.extend x)
  obtain ⟨B,hB⟩ := ht.bounded
  exact MemLp.of_bound hm.aestronglyMeasurable B (.of_forall fun q => by
    rw [Real.norm_eq_abs]; exact hB _ _)

theorem corner (h : Reported ν p P κ δ) (hk : 1 ≤ k)
    (hf : Faces P μ k n (R+1) X) (hX : 0 ≤ X)
    (hv : v ∈ box m) (hn : m+(R+1) ≤ n) :
    lpNorm (boxCut P v (Upper v (R+1)) - boxCut P v (Upper v R)) k μ ≤ 24*X := by
  let u := Upper v (R+1)
  let j₁ := update u 0 (u 0 - 1)
  let j₂ := update j₁ 1 (j₁ 1 - 1)
  have hu : update j₂ 2 (j₂ 2 - 1) = Upper v R := by
    funext i
    fin_cases i <;> simp [j₂,j₁,u,Upper] <;> omega
  have he (b : Site) (j : Fin 3) (hj : b j - v j = (R+1:ℕ))
      (hb : ∀ i, b i - v i ≤ (R+1:ℕ)) :
      lpNorm (boxCut P v b - boxCut P v (update b j (b j-1))) k μ ≤ 8*X := by
    refine edge h hk hf hX hj hb (fun x hx => (box_mem_iff _ _).mpr fun i => ?_)
    have := hb i
    have := mem_cells.mp hx i
    have := (box_mem_iff _ _).mp hv i
    omega
  have h₁ := he u 0 (by simp [u,Upper]) (by intro i; simp [u,Upper])
  have h₂ := he j₁ 1 (by simp [j₁,u,Upper]) (by intro i; fin_cases i <;> simp [j₁,u,Upper]; omega)
  have h₃ := he j₂ 2 (by simp [j₂,j₁,u,Upper])
    (by intro i; fin_cases i <;> simp [j₂,j₁,u,Upper] <;> omega)
  rw [hu] at h₃
  refine (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (finite_cut h v u k)
    (finite_cut h v j₁ k) (by exact_mod_cast hk)).trans ?_
  refine (add_le_add h₁ ((lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (finite_cut h v j₁ k)
    (finite_cut h v j₂ k) (by exact_mod_cast hk)).trans (add_le_add h₂ h₃))).trans ?_
  linarith

theorem rung_step (h : Reported ν p P κ δ) (hk : 1 ≤ k)
    (hf : Faces P μ k n (R+1) X) (hX : 0 ≤ X)
    (hv : v ∈ box m) (hn : m+(R+1) ≤ n) :
    lpNorm (fun q => rungAt ν P (R+1) v q.1 q.2 - rungAt ν P R v q.1 q.2) k μ ≤ 24*X := by
  simp_rw [rungAt_eq h,sub_sub_sub_cancel_right]
  exact corner h hk hf hX hv hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
