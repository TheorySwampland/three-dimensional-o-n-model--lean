module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Full

/-! Number the outputs of the report by a fixed finite ordinal.
On indices outside a large set use any one valid randomization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {S T : Type} [Fintype S] [Fintype T] {A K Y : Set Site} {d : ℝ}
    {Z : S → Reading}

theorem Forecast.relabel (hc : Forecast A K Y Z d) (e : T ≃ S) :
    Forecast A K Y (fun t => Z (e t)) d := by
  intro C hC I _ _ _ g hg hG
  obtain ⟨R,hr,hs,hf⟩ := hc C hC g hg hG
  refine ⟨fun t => R (e t),fun t => hr (e t),fun t => hs (e t),?_⟩
  intro F hm hd hb
  let L := fun s => F (e.symm s)
  have h := hf L (fun _ _ => hm _ _) (fun _ _ => hd _ _) (fun _ _ _ => hb _ _ _)
  have he (σ) : discrepancy g (fun t => Z (e t)) (fun t => R (e t)) F σ =
      discrepancy g Z R L σ := by
    unfold discrepancy
    rw [← e.sum_comp (fun s => Z s σ * (L s (g σ) σ - ∑ i, L s i σ * R s i σ))]
    simp only [L,Equiv.symm_apply_apply]
  simp_rw [he]
  exact h

theorem assign {ι I : Type*} {l : Filter ι} [l.NeBot]
    (P : ι → (I → S → ℝ) → Prop)
    (h : ∀ᶠ i in l, ∃ y : I → S → ℝ, (∀ k s, y k s ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ k, ∑ s, y k s = 1) ∧ P i y) :
    ∃ y : ι → I → Fin (Fintype.card S) → ℝ,
      (∀ i k s, y i k s ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i k, ∑ s, y i k s = 1) ∧
        ∀ᶠ i in l, P i (fun k s => y i k (Fintype.equivFin S s)) := by
  let Good := fun y : I → S → ℝ =>
    (∀ k s, y k s ∈ Set.Icc (0:ℝ) 1) ∧ (∀ k, ∑ s, y k s = 1)
  obtain ⟨_,z,hz,ho,_⟩ := h.exists
  have hx (i) : ∃ y, Good y ∧ ((∃ y, Good y ∧ P i y) → P i y) := by
    by_cases hi : ∃ y, Good y ∧ P i y
    · obtain ⟨y,hy,he⟩ := hi
      exact ⟨y,hy,fun _ => he⟩
    exact ⟨z,⟨hz,ho⟩,fun he => (hi he).elim⟩
  choose y hy he using hx
  let e := Fintype.equivFin S
  refine ⟨fun i k s => y i k (e.symm s),fun i k s => (hy i).1 k (e.symm s),
    fun i k => (e.symm.sum_comp _).trans ((hy i).2 k),?_⟩
  filter_upwards [h] with i hi
  obtain ⟨a,ha,hb,hc⟩ := hi
  simp only [e,Equiv.symm_apply_apply]
  exact he i ⟨a,⟨ha,hb⟩,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
