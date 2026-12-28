module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Axis

/-! Real local preparation by induction on dimension. The rank
of the domain and of the lifted chart are the same. Neither a
finite atlas nor a degree uniform over visits is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Module
open scoped Topology

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ}

theorem Prepared.resolves (h : Prepared f) : Resolves f := by
  intro x hx
  exact (Pull.id hx).finish (by simp) h

theorem step {k : ℕ} (hd : Dimension k) : Dimension (k+1) := by
  classical
  intro ι _ hk f hf hn
  by_cases hz : f 0 = 0
  · obtain ⟨v,i,hi,he⟩ := direction hf hz hn
    have hc : Fintype.card {j : ι // j ≠ i} = k := by
      rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq,hk,Nat.add_sub_cancel]
    have hdim : finrank ℝ (Base i × ℝ) = finrank ℝ (ι → ℝ) := by
      simp [Module.finrank_prod,Base,hc,hk]
    obtain ⟨m,hm⟩ := normal_axis v i hf he
    have ha := hf.comp_of_eq (analytic_insert v i) (insert_zero v i)
    have hp := regular hd m hc (Prepared.unit analyticAt_const (one_ne_zero : (1:ℝ) ≠ 0)) ha hm
    simp only [one_mul] at hp
    intro x hx
    have hu : erase v i 0 = 0 := by ext <;> simp [erase]
    have ht := (analytic_erase v i).continuousAt.tendsto.comp hx
    rw [hu] at ht
    have hv : Pull x (erase v i ∘ x) (insert v i) id :=
      ⟨tendsto_id,ht,analytic_insert _ _,insert_zero _ _,
        Eventually.of_forall fun n => insert_erase v i hi (x n)⟩
    exact hv.resolve hdim hp
  exact (Prepared.unit hf hz).resolves

theorem dimension (k : ℕ) : Dimension k := by
  induction k with
  | zero =>
    intro ι _ hc f hf hn
    apply Prepared.resolves
    apply Prepared.unit hf
    intro hz
    obtain ⟨_,i,_⟩ := direction hf hz hn
    exact (Fintype.card_pos_iff.mpr ⟨i⟩).ne' hc
  | succ k ih => exact step ih

theorem scalar {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → ℝ} (hf : AnalyticAt ℝ F 0) (hn : ¬∀ᶠ x in 𝓝 0, F x = 0) : Resolves F := by
  let e := (finBasis ℝ X).equivFunL
  have h₂ := e.symm.toContinuousLinearMap.analyticAt 0
  have hg : AnalyticAt ℝ (F ∘ e.symm) 0 := hf.comp_of_eq h₂ (map_zero _)
  have hu : ¬∀ᶠ z in 𝓝 0, (F ∘ e.symm) z = 0 := by
    intro hz
    apply hn
    have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    filter_upwards [ht.eventually hz] with z he
    simpa using he
  have hh := dimension _ rfl hg hu
  intro x hx
  have ht : Tendsto (e ∘ x) atTop (𝓝 0) := by
    simpa using (e.continuous.tendsto 0).comp hx
  have hp : Pull x (e ∘ x) e.symm id :=
    ⟨tendsto_id,ht,h₂,map_zero _,Eventually.of_forall fun _ => e.symm_apply_apply _⟩
  exact hp.resolve e.symm.toLinearEquiv.finrank_eq hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
