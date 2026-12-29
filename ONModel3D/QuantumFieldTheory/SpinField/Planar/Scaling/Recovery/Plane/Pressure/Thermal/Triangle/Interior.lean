module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Cube

/-! Inside each square the lifted normal can turn or reverse. These
steps remain ordinary internal edges on both sides of a seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open StatisticalMechanics PhaseDiagram
open Seam

variable {m L : ℕ+}

def Interior (z : ZMod L.val) (p q : Square m) : Prop :=
  ∃ e ∉ vertical (shape m) L, (graph m L).Joins e (z,p) (z,q)

theorem Interior.symm {z : ZMod L.val} {p q : Square m} (h : Interior z p q) :
    Interior z q p := by
  obtain ⟨e,he,hj⟩ := h
  exact ⟨e,he,Or.symm hj⟩

theorem Interior.along (z : ZMod L.val) (a : Fin 2) {p q : Square m}
    (hp : p.coord a + 1 < m.val) (he : (Gluing.flat (shape m)).step a p = q) :
    Interior z p q := by
  let e : Edge m L := ((z,p),a.succ)
  have hn : e ∉ vertical (shape m) L := by
    intro hc
    obtain ⟨j,hj,h⟩ := mem_vertical.mp hc
    have ha : a = j := Fin.succ_inj.mp hj
    subst j
    exact hp.not_ge h
  refine ⟨e,hn,Or.inl ⟨(off_cut e hn).1,((off_cut e hn).2).trans ?_⟩⟩
  exact (dirs_spin (· + 1 : ZMod L.val → ZMod L.val) (Gluing.flat (shape m)) a (z,p)).trans (Prod.ext rfl he)

theorem Interior.normal_step (z : ZMod L.val) (i j k : Fin 2) {d v : ℤ}
    (hd : Valid m d) (hd' : Valid m (d+1)) (hv : Valid m v) :
    Interior z (position m i j k d v) (position m i j k (d+1) v) := by
  by_cases hi : i = 0
  · subst i
    refine (along z _ ?_ (step_normal_far m j k hd hd' hv)).symm
    rw [position_normal m 0 j k v hd']
    have := hd.1
    simp only [depth,ite_true]
    omega
  refine along z _ ?_ (step_normal_near m i j k hi hd hd' hv)
  rw [position_normal m i j k v hd,depth,ite_eq_right hi]
  exact hd'.2

variable {n : ℕ} {x u v : ℤ} (z : ZMod L.val) (i j : Fin 2)
    (h₀ : (2*n : ℤ) ≤ x) (h₁ : x+2*n < m.val)

include h₀ h₁ in
theorem interior_tangent (hu : Within n u) (hv : Within n v) (hv' : Within n (v+1)) :
    Interior z (cell m i j x u v) (cell m i j x u (v+1)) := by
  have hd := distance_valid m h₀ h₁ hu
  have ht := tangent_valid m h₀ h₁ hv
  have ht' : Valid m (x+v+1) := by
    rw [add_assoc]
    exact tangent_valid m h₀ h₁ hv'
  unfold cell
  rw [← add_assoc]
  refine Interior.along z _ ?_ (step_tangent m i j (side u) hd ht ht')
  rw [position_tangent m i j _ _ ht]
  exact ht'.2

include h₀ h₁ in
theorem interior_normal (hu : Within n u) (hu' : Within n (u+1)) (hn : u ≠ 0)
    (hv : Within n v) :
    Interior z (cell m i j x u v) (cell m i j x (u+1) v) := by
  have hd := distance_valid m h₀ h₁ hu
  have hd' := distance_valid m h₀ h₁ hu'
  have ht := tangent_valid m h₀ h₁ hv
  by_cases h : u ≤ 0
  · have h' : u+1 ≤ 0 := by omega
    have hdif : distance u = distance (u+1) + 1 := by
      simp only [distance,ite_eq_left h,ite_eq_left h']
      omega
    rw [hdif] at hd
    unfold cell
    rw [hdif,side,side,ite_eq_left h,ite_eq_left h']
    exact (Interior.normal_step z i j 0 hd' hd ht).symm
  have h' : ¬u+1 ≤ 0 := by omega
  have hdif : distance (u+1) = distance u + 1 := by
    simp only [distance,ite_eq_right h,ite_eq_right h']
    omega
  rw [hdif] at hd'
  unfold cell
  rw [hdif,side,side,ite_eq_right h,ite_eq_right h']
  exact Interior.normal_step z i j 1 hd hd' ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
