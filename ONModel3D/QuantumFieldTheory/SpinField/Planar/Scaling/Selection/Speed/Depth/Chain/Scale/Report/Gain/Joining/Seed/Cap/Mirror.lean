module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Cube
import Mathlib.Tactic.Ring

/-! Read the magnetic bin from the positive side and the exterior
weight from the negative side. The quadratic row price then costs
only the paired exterior partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open Recovery
open Recovery.Cell (Row atom read information)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {b : ℕ → Cut} {Y : ℕ → Ω → ℝ} {j : ℕ} {D : ℝ}

open QFTInfra.Foundation
variable {A B : ℕ → Set Site} {U : Set (Point 2)} {μ : FieldLaw 2}

open Reference
open Shield.Frontier (Bounded)

theorem cost_eq {G : Field 2 → ℝ} (hG : Bounded G)
    (μ : FieldLaw 2) (b : ℕ → Cut) (j : ℕ) (f : Row j → ℝ) :
    cost (fun r => μ.toMeasure.real {ω | read b j ω = r})
      (fun r => ∫ ω in {ω | read b j ω = r}, G ω ∂μ.toMeasure) f =
      ∫ ω, 2*G ω*f (read b j ω) - f (read b j ω)^2 ∂μ.toMeasure := by
  let A (r : Row j) := {ω | read b j ω = r}
  have hm (r) : MeasurableSet (A r) := Cell.measurable_read b j (measurableSet_singleton r)
  have hd : Pairwise (Function.onFun Disjoint A) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ ha hb => h (Eq.trans (Eq.symm ha) hb)
  let W (ω : Field 2) := 2*G ω*f (read b j ω) - f (read b j ω)^2
  have he (r) : Set.EqOn W (fun ω => 2*G ω*f r - f r^2) (A r) := by
    intro ω hω
    simp only [W,show read b j ω = r from hω]
  have hi (r) : IntegrableOn W (A r) μ.toMeasure :=
    ((((hG.integrable μ.toMeasure).const_mul _).mul_const _).sub (integrable_const _)).integrableOn.congr_fun
      (he r).symm (hm r)
  have ht := integral_iUnion_fintype hm hd hi
  rw [show (⋃ r, A r) = Set.univ from Set.eq_univ_of_forall fun ω =>
    Set.mem_iUnion.mpr ⟨read b j ω,rfl⟩,setIntegral_univ] at ht
  refine (sum_congr rfl fun r _ => ?_).trans ht.symm
  rw [setIntegral_congr_fun (hm r) (he r),
    integral_sub (((hG.integrable _).const_mul _).mul_const _) (integrable_const _),
    integral_mul_const,integral_const_mul,setIntegral_const,smul_eq_mul]

def Mirror (μ : FieldLaw 2) (b : ℕ → Cut) (G : Field 2 → ℝ) (D : ℝ) :=
  ∀ j : ℕ, ∃ (I : Type) (u v : I → SpinTest 2) (g : (I → ℝ) → ℝ)
      (k : (I → ℝ) → Row j),
    Reflection.FinitePositive μ u v ∧ Bounded g ∧ Measurable k ∧
      G = g ∘ Reflection.read v ∧ read b j = k ∘ Reflection.read u ∧
      4*(∫ ω, g (Reflection.read v ω)*g (Reflection.read u ω) ∂μ.toMeasure) ≤ D^2

theorem Mirror.tables {G : Field 2 → ℝ} (h : Mirror μ b G D)
    (hq : ∀ j (r : Row j),
      Tendsto (fun i => ∫ σ in atom b j (field S z (a i)) r, Y i σ ∂ν.toMeasure)
        atTop (𝓝 (∫ ω in {ω | read b j ω = r}, G ω ∂μ.toMeasure))) :
    Tables ν S z a μ b Y D := by
  intro j
  refine ⟨_,hq j,?_⟩
  intro f hf
  obtain ⟨I,u,v,g,k,hp,hg,hk,hg',hk',hd⟩ := h j
  have hb : Bounded (f ∘ k) :=
    ⟨(measurable_of_finite f).comp hk,fun y => (hf _).1,fun y => (hf _).2⟩
  have hl (u : I → SpinTest 2) (Z : (I → ℝ) → ℝ) (hz : Bounded Z) :
      Bounded (Z ∘ Reflection.read u) :=
    ⟨hz.measurable.comp (Reflection.measurable_read u),fun _ => hz.lower _,fun _ => hz.upper _⟩
  have hG : Bounded G := by rw [hg']; exact hl v g hg
  rw [cost_eq hG,hg',hk']
  exact (dual (hl u _ hb) (hl v _ hg) (hl v _ hb) (hl u _ hg)
    (diagonal hp hb) (reflected hp hb hg)).trans (by simpa only [Function.comp_apply,mul_comm] using hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
