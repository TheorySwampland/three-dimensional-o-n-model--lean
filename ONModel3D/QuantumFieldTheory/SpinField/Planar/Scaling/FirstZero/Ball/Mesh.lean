module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Independent meshes allow the two arguments to have arbitrary,
unrelated cluster laws. A common equality of first readings is
unchanged by a simultaneous constant change of units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical NonGaussian Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {μ η : FieldLaw 2} {B C : Source}

private theorem compare_limits {f g : Spacing → ℝ} {u v : ℝ} {a b : ℕ → Spacing}
    (ha : Vanishing a) (hb' : Vanishing b)
    (h₁ : Tendsto (fun j => f (a j)) atTop (𝓝 u))
    (h₂ : Tendsto (fun j => g (b j)) atTop (𝓝 v))
    (ht : Tendsto (fun p : Spacing × Spacing => max (f p.1 - g p.2) 0) atBot (𝓝 0)) :
    u ≤ v := by
  have hd : Tendsto (fun j => (a j,b j)) atTop atBot := by
    rw [← prod_atBot_atBot_eq]
    exact (Ratio.tendsto_atBot_of_vanishing ha).prodMk
      (Ratio.tendsto_atBot_of_vanishing hb')
  have he := tendsto_nhds_unique ((h₁.sub h₂).max (tendsto_const_nhds (x := (0:ℝ))))
    (ht.comp hd)
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq he)

theorem compare_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : μ ∈ clusterLaws ν S p) (hn : η ∈ clusterLaws ν S p) (hb : Valid B) (hc : Valid C)
    (ht : Tendsto (fun a : Spacing × Spacing =>
      max (parameter ν S p B a.1 - parameter ν S p C a.2) 0) atBot (𝓝 0)) :
    first μ B ≤ first η C := by
  obtain ⟨a,ha,hl⟩ := Heat.cluster_limit hν hS hp hm
  obtain ⟨b,hb',hl'⟩ := Heat.cluster_limit hν hS hp hn
  have h₁ : Tendsto (fun j => parameter ν S p B (a j)) atTop (𝓝 (first μ B)) :=
    first_tendsto (X := fun j => law ν S (probeUnit ν S p) (a j))
      (fun j => law_regular hν hS _ (a j)) hl hb
  have h₂ : Tendsto (fun j => parameter ν S p C (b j)) atTop (𝓝 (first η C)) :=
    first_tendsto (X := fun j => law ν S (probeUnit ν S p) (b j))
      (fun j => law_regular hν hS _ (b j)) hl' hc
  exact compare_limits (f := parameter ν S p B) (g := parameter ν S p C) ha hb' h₁ h₂ ht

theorem mesh_of_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ)
    (hb : Valid B) (hc : Valid C) (he : first μ B = first μ C) :
    Tendsto (fun a : Spacing × Spacing =>
      max (parameter ν S p B a.1 - parameter ν S p C a.2) 0) atBot (𝓝 0) := by
  rw [← prod_atBot_atBot_eq]
  have ht := (parameter_tendsto hν hS hl hb).comp
    (tendsto_fst (g := (atBot : Filter Spacing)))
  have hu := (parameter_tendsto hν hS hl hc).comp
    (tendsto_snd (f := (atBot : Filter Spacing)))
  have hv := (ht.sub hu).max (tendsto_const_nhds (x := (0:ℝ)))
  rw [he,sub_self,max_self] at hv
  exact hv

theorem eq_of_multiple (hn : RegularLaw η) (hm : IsPositiveMultiple μ η)
    (hb : Valid B) (hc : Valid C) (he : first η B = first η C) :
    first μ B = first μ C := by
  obtain ⟨d,rfl⟩ := hm
  rw [first_smul (continuous_generator hn hb).continuousAt d.property,
    first_smul (continuous_generator hn hc).continuousAt d.property,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
