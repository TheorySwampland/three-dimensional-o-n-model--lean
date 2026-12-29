module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Finest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Width

/-! A canonical reading of the covariance law at two units of axial separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H b α κ : ℝ}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}


def slope (W : Grid.Window) (Y : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (A : ℝ) (j : Fin 3) (Q : FieldLaw 2) (ε : ℝ) : ℝ :=
  if he : 0 < ε then limUnder (𝓝[>] (0:ℝ)) (fun u =>
    increment Q W Y k hk (depth A ε) ⟨ε,he⟩ 1 j u / u) else 0

def value (W : Grid.Window) (Y : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (A : ℝ) (j : Fin 3) (Q : FieldLaw 2) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => slope W Y k hk A j Q ε ^ 2)

theorem mesh_limit (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (ha : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H b)
    (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (Response.mesh (n i))) atTop (𝓝 Q)) (j : Fin 3) :
    let U := Net.reading W ν Y k
    let h₁ := (by norm_num : (1:ℝ) ≤ 4).trans hk
    ∃ L : ℝ, Tendsto (slope W Y k h₁ A j Q) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun i => (n i:ℝ)^4 * Shell.mirror ν
        (divergence (Change.reading U (reportScale α κ) A (n i)) j) (n i)) atTop (𝓝 L) := by
  intro U h₁
  obtain ⟨δ,B,hδ,_,hf⟩ := freeze hν hk hA ha hU hr one_pos le_rfl
  have ht := Response.Coarse.tendsto_spacing
  have hb := ((ht.rpow_const (Or.inr hδ.le)).const_mul B).add (ht.const_mul B)
  rw [Real.zero_rpow hδ.ne',mul_zero,add_zero] at hb
  let Z (ε : ℝ) (i : ℕ) := (n i:ℝ)^4 * Shell.mirror ν
    (divergence (U ((n i:ℝ)*ε) (depth A ε)) j) (n i)
  refine agreement (Y := Z) hb ?_
  filter_upwards [hf,finest hν hS hp hn hl W Y k h₁ hk hA one_pos j,
    Response.Coarse.positive] with ε herr hlim he
  obtain ⟨L,hu,hN⟩ := hlim he
  rw [slope,dite_eq_left he,hu.limUnder_eq]
  refine ⟨?_,?_⟩
  · simpa only [one_mul,Nat.floor_natCast] using hN
  filter_upwards [hn.eventually herr] with i hi
  simpa only [one_mul,Nat.floor_natCast] using hi j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
