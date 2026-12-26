module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup

/-! Positivity and exchange symmetries of the four-point reading,
including its zero extension on same-sign diagonals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Scaling Scaling.Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {x y u v : Point 2}

theorem Cross.disjoint (hc : Cross x y u v) : [x,y].Disjoint [u,v] := by
  intro a ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl
  · exact hb.elim hc.1 hc.2.1
  · exact hb.elim hc.2.2.1 hc.2.2.2

theorem Cross.nodup (hc : Cross x y u v) (hx : x ≠ y) (hu : u ≠ v) :
    ([x,y] ++ [u,v]).Nodup := by
  refine List.nodup_append.mpr ⟨by simp [hx], by simp [hu], ?_⟩
  exact fun _ ha _ hb he => hc.disjoint ha (he.symm ▸ hb)

theorem exact_list (h : Data ν S z μ Δ α) (hc : Cross x y u v) (hx : x ≠ y) (hu : u ≠ v) :
    F ν z x y u v = Spot.list ν z [x,y] [u,v] := by
  rw [F, ite_eq_right (not_or.mpr ⟨hx, hu⟩)]
  exact Cloud.joint_of_nodup h.toInput h.grid (hc.nodup hx hu)

theorem nonneg (h : Data ν S z μ Δ α) (hc : Cross x y u v) : 0 ≤ F ν z x y u v := by
  unfold F
  exact ite_nonneg le_rfl (Cloud.joint_nonneg h.toRegular h.grid hc.disjoint)

theorem swap (h : Data ν S z μ Δ α) (hc : Cross x y u v) :
    F ν z x y u v = F ν z u v x y := by
  simp only [F, or_comm, Cloud.joint_comm h.toRegular h.grid hc.disjoint]

theorem comm_left (ν : State) (z : UnitFn) (x y u v : Point 2) :
    F ν z x y u v = F ν z y x u v := by
  simp only [F, eq_comm (a := x) (b := y),
    Cloud.joint_perm ν z (List.Perm.swap y x []) (List.Perm.refl [u,v])]

theorem comm_right (ν : State) (z : UnitFn) (x y u v : Point 2) :
    F ν z x y u v = F ν z x y v u := by
  simp only [F, eq_comm (a := u) (b := v),
    Cloud.joint_perm ν z (List.Perm.refl [x,y]) (List.Perm.swap v u [])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
