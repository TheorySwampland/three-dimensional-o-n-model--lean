module

public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Data

/-! The even cubic torus as a simple directed graph with three free axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus

open Finset MeasureTheory PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter
open Stiffness.Slab (profile torusKernel fieldKernel)
open ExternalField.Decay (graphAction)

variable {N : ℕ+} {D β : ℝ} {L : Side}

theorem simple (e₁ e₂ : Edge L) (hx : e₁.1 = e₂.1)
    (hy : Large.target (project L) e₁ = Large.target (project L) e₂) : e₁ = e₂ := by
  apply Prod.ext hx
  simp only [Large.target,hx,Threshold.project_step,add_right_inj] at hy
  let _ : Fact (1 < L.val) := ⟨(show 1 < 4 by decide).trans_le L.property.2⟩
  by_contra h
  simpa [Pi.single_eq_of_ne h] using congrFun hy e₁.2

theorem directed (e₁ e₂ : Edge L) (hx : e₁.1 = Large.target (project L) e₂)
    (hy : Large.target (project L) e₁ = e₂.1) : False := by
  have hz : (Pi.single e₂.2 1 : Cube L) + Pi.single e₁.2 1 = 0 := by
    simp only [Large.target,Threshold.project_step] at hx hy
    rwa [hx,add_assoc,add_eq_left] at hy
  let _ : Fact (1 < L.val) := ⟨(show 1 < 4 by decide).trans_le L.property.2⟩
  by_cases h : e₂.2 = e₁.2
  · have ha := congrFun hz e₁.2
    simp only [h,Pi.add_apply,Pi.single_eq_same,Pi.zero_apply] at ha
    have hb : ((2:ℕ) : ZMod L.val) = 0 := by norm_num; simpa only [one_add_one_eq_two] using ha
    have hc := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hb)
    exact (by have := L.property.2; omega)
  simpa [Pi.single_eq_of_ne (Ne.symm h)] using congrFun hz e₁.2

def frame (G : Data N D) (L : Side) : Frame N (Cube L) (Edge L) D where
  u := Prod.fst
  v := Large.target (project L)
  J := fun _ => G.β
  i := G.i
  j := G.j
  k := G.k
  w := fun _ => G.w
  ij := G.ij
  ik := G.ik
  jk := G.jk
  off := off
  simple := simple
  directed := directed
  ferro _ := G.pos.le
  strength _ := G.upper
  degree := degree
  nonneg := G.pos.le.trans G.upper
  free_i _ := G.free_i
  free_j _ := G.free_j
  free_k _ := G.free_k
  background := by
    rcases G.background with hw|⟨l,a,hi,hj,hk,hN,ha,ha',hw⟩
    · exact .inl (by rw [hw]; rfl)
    exact .inr ⟨l,a,hi,hj,hk,hN,ha,ha',by rw [hw]; rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus
end
