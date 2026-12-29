module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Terminal

/-! Remove the rounded time exactly after the two width limits, on the physical network from the selected table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection Selection.Observation.Estimate
open Discrete.Change (Uniform VaryRoot)
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (terminal tendsto_terminal initial Table Template)
open Speed (spacing)
open scoped Topology

variable {ν : Grid.Law}
    {k : ℕ} {D A C γ c H b α κ : ℝ} {hk : 4 ≤ (k:ℝ)}
    (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 ≤ A) (ha : Parameters α κ)
    (hU : Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hr : VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    {ξ t₀ K : ℝ} {T : Template (signal (trajectory ν k hk D α κ A))}

include hν hA ha hU hr

theorem axial_value (j : Fin 3)
    (hT : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K)
    (hj : ∀ u, T.X u = vector (spacing u) (trajectory ν k hk D α κ A u) j) :
    let h₁ := (by norm_num : (1:ℝ) ≤ 4).trans hk
    let R := value (Grid.Window.standard k hk) (Grid.heights k D) k h₁ A j
    ∀ {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2},
      IsRawField S → p ≠ 0 → ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop →
        Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q) →
          Tendsto (raw ν (trajectory ν k hk D α κ A) j ∘ t) atTop (𝓝 (R Q)) := by
  intro h₁ R S p Q hS hp t ht hl
  let n := terminal ∘ t
  have hn : Tendsto n atTop atTop := tendsto_terminal.comp ht
  obtain ⟨L,hs,hL⟩ := mesh_limit hν hk hA ha hU hr hS hp hn
    (Report.Mesh.terminal hν hS hp ht hl) j
  change Tendsto _ _ (𝓝 (value _ _ _ _ _ _ Q))
  rw [value,(hs.pow 2).limUnder_eq]
  have hq : Tendsto (fun i => (n i:ℝ) / Real.exp (t i)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (Real.tendsto_exp_atTop.comp ht)
  have hx := (((hq.inv₀ one_ne_zero).pow 4).mul hL).pow 2
  rw [inv_one,one_pow,one_mul] at hx
  refine hx.congr' ?_
  filter_upwards [ht.eventually (raw_eq hν hT j hj),hn.eventually (eventually_gt_atTop 0)]
    with i hi hi'
  rw [Function.comp_apply,hi,hj]
  simp only [vector,Shell.mirror_smul,spacing,Real.exp_neg,inv_inv,
    abs_of_nonneg (by positivity : 0 ≤ Real.exp (t i)^4)]
  rw [inv_div,← mul_assoc,← mul_pow,div_mul_cancel₀ _ (Nat.cast_pos.mpr hi').ne']
  rfl

theorem axial (j : Fin 3)
    (hT : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K)
    (hj : ∀ u, T.X u = vector (spacing u) (trajectory ν k hk D α κ A u) j) :
    ∃ R : FieldLaw 2 → ℝ,
      ∀ {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2},
        IsRawField S → p ≠ 0 → ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop →
          Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q) →
            Tendsto (raw ν (trajectory ν k hk D α κ A) j ∘ t) atTop (𝓝 (R Q)) := by
  exact ⟨_,axial_value hν hA ha hU hr j hT hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
