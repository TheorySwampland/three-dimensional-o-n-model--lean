module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines

/-! Every chain level uses a bounded number of marked positions. The bound depends only on the geometric margin, before choosing a depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

variable {s : Shape} {B ε : ℝ} {x : Data s}
    {u v : Atom s} {w : Multiset (Atom s)}

def Closes {T : Type} (f : Point 2 → T) (ε : ℝ) :=
  ∀ p q : Point 2, radius p ≤ 4 → radius q ≤ 4 → f p = f q → radius (p-q) ≤ 2*ε

theorem net (he : 0 < ε) :
    ∃ (T : Type) (_ : Fintype T) (f : Point 2 → T), Closes f ε := by
  obtain ⟨t,_,ht,h⟩ := (isCompact_closedBall (0 : Point 2) 4).finite_cover_balls (half_pos he)
  have hr (p : Point 2) (hp : radius p ≤ 4) : ∃ y : t, dist p y.val < ε/2 := by
    have hs : p ∈ Metric.closedBall (0 : Point 2) 4 :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Current.Multiple.norm_le_radius p).trans hp)
    obtain ⟨y,hy,hp⟩ := Set.mem_iUnion₂.mp (h hs)
    exact ⟨⟨y,hy⟩,Metric.mem_ball.mp hp⟩
  let : Fintype t := ht.fintype
  let f (p : Point 2) : Option t := if h : radius p ≤ 4 then some (hr p h).choose else none
  refine ⟨Option t,inferInstance,f,?_⟩
  intro p q hp hq h₀
  have hy : (hr p hp).choose = (hr q hq).choose := by
    simpa only [f,dite_eq_left hp,dite_eq_left hq,Option.some.injEq] using h₀
  have h₁ := (hr p hp).choose_spec
  rw [hy] at h₁
  have h₂ := (hr q hq).choose_spec
  have hh : ‖p-q‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add h₁.le h₂.le).trans_eq (add_halves ε))
  exact (Current.Multiple.radius_le_norm _).trans (mul_le_mul_of_nonneg_left hh zero_le_two)

variable {T : Type} {f : Point 2 → T}

def key (f : Point 2 → T) : (a : Atom s) → Allowed a → Leg s ⊕ (Mark s × T)
  | .inl i,_ => .inl i
  | .inr (i,j,p,_),h => .inr (⟨i,⟨j,h.1⟩⟩,f p)

theorem distinct (hf : Closes f ε) (hB : 0 < B) (he : 0 ≤ ε) (hu : Allowed u) (hv : Allowed v)
    (ha : Apart B ε x u v) : key f u hu ≠ key f v hv := by
  rcases u with i | ⟨i,j,p,k⟩ <;> rcases v with l | ⟨a,b,q,c⟩
  · intro h
    have he : i = l := Sum.inl.inj h
    subst l
    exact ha.ne hB he rfl
  · exact fun h => Sum.inl_ne_inr h
  · exact fun h => Sum.inr_ne_inl h
  intro h
  have hh := Prod.mk.inj (Sum.inr.inj h)
  obtain ⟨rfl,hj⟩ := Sigma.mk.inj hh.1
  have he : j = b := congrArg Fin.val (eq_of_heq hj)
  subst b
  have h₀ := hf p q hu.2 hv.2 hh.2
  have hs := scale_pos hB x i j
  rw [Apart,loc,loc,unit,unit,add_sub_add_left_eq_sub,← smul_sub,
    Stress.Geometry.radius_smul hs.le] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left h₀ hs.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
