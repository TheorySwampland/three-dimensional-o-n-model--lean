module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Linear

/-! Extend the reverse exchange for a designated pair to positive finite
linear combinations. The moving marked label occurs once in each term,
either as the new partner or as one of the surviving positive labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

open NonGaussian

variable {ν : State} {x y u v : Test} {p n s t : List Test} {a b : ℝ}

def Reverse (ν : State) (x y : Test) (p n : List Test) : Prop :=
  (value ν [x] [y]).re * (value ν p n).re ≤ (value ν (x::p) (y::n)).re +
    mark (fun w m => (value ν [w] [y]).re * (value ν (x::m) n).re) p

private theorem combine {L U V L₁ U₁ V₁ L₂ U₂ V₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : L₁ ≤ U₁ + V₁) (hv : L₂ ≤ U₂ + V₂)
    (hl : L = a * L₁ + b * L₂) (hu' : U = a * U₁ + b * U₂) (hv' : V = a * V₁ + b * V₂) :
    L ≤ U + V := by
  rw [hl,hu',hv']
  linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb]

private theorem head_left (ν : State) (p n : List Test) (u v : Test) (a b : ℝ) :
    (value ν ((a • u + b • v)::p) n).re =
      a * (value ν (u::p) n).re + b * (value ν (v::p) n).re := by
  simpa only [List.nil_append,Complex.add_re,Complex.re_ofReal_mul] using
    congrArg Complex.re (value_left ν [] p n u v a b)

private theorem head_right (ν : State) (p n : List Test) (u v : Test) (a b : ℝ) :
    (value ν p ((a • u + b • v)::n)).re =
      a * (value ν p (u::n)).re + b * (value ν p (v::n)).re := by
  simpa only [List.nil_append,Complex.add_re,Complex.re_ofReal_mul] using
    congrArg Complex.re (value_right ν p [] n u v a b)

private theorem mix_source (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : Reverse ν u y p n) (hv : Reverse ν v y p n) : Reverse ν (a • u + b • v) y p n := by
  unfold Reverse at *
  apply combine ha hb hu hv
  · rw [head_left,add_mul,mul_assoc,mul_assoc]
  · exact head_left ..
  · apply mark_combine
    intro w m
    rw [head_left,mul_add,mul_left_comm _ a,mul_left_comm _ b]

private theorem mix_sink (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : Reverse ν x u p n) (hv : Reverse ν x v p n) : Reverse ν x (a • u + b • v) p n := by
  unfold Reverse at *
  apply combine ha hb hu hv
  · rw [head_right,add_mul,mul_assoc,mul_assoc]
  · exact head_right ..
  · apply mark_combine
    intro w m
    rw [head_right,add_mul,mul_assoc,mul_assoc]

private theorem mix_positive (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : Reverse ν x y (s ++ u::t) n) (hv : Reverse ν x y (s ++ v::t) n) :
    Reverse ν x y (s ++ (a • u + b • v)::t) n := by
  unfold Reverse at *
  apply combine ha hb hu hv
  · rw [value_left,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      mul_add,mul_left_comm _ a,mul_left_comm _ b]
  · rw [← List.cons_append,value_left,Complex.add_re,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,List.cons_append,List.cons_append]
  · apply mark_insert
    · intro m
      rw [head_left,add_mul,mul_assoc,mul_assoc]
    · intro w l r
      rw [← List.cons_append,value_left,Complex.add_re,Complex.re_ofReal_mul,
        Complex.re_ofReal_mul,List.cons_append,List.cons_append,
        mul_add,mul_left_comm _ a,mul_left_comm _ b]

private theorem mix_negative (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : Reverse ν x y p (s ++ u::t)) (hv : Reverse ν x y p (s ++ v::t)) :
    Reverse ν x y p (s ++ (a • u + b • v)::t) := by
  unfold Reverse at *
  apply combine ha hb hu hv
  · rw [value_right,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      mul_add,mul_left_comm _ a,mul_left_comm _ b]
  · rw [← List.cons_append,value_right,Complex.add_re,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,List.cons_append,List.cons_append]
  · apply mark_combine
    intro w m
    rw [value_right,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      mul_add,mul_left_comm _ a,mul_left_comm _ b]

private theorem reverse_sites (hν : IsFreeBoundaryState betaChi ν) (a b : Site) (p n : List Site) :
    Reverse ν (spin a) (spin b) (p.map spin) (n.map spin) := by
  rw [Reverse,← List.map_cons,← List.map_cons,mark_map,value_spin,value_spin]
  have hpair (u v : Site) : value ν [spin u] [spin v] = siteMoment ν [u] [v] :=
    value_spin ν [u] [v]
  simp only [hpair,← List.map_cons,value_spin]
  exact site_reverse hν a b p n

theorem reverse_bound (hν : IsFreeBoundaryState betaChi ν) (hx : Positive x)
    (hy : Positive y) (hp : All p) (hn : All n) : Reverse ν x y p n := by
  induction hx with
  | mix _ _ ha hb hu hv => exact mix_source ha hb hu hv
  | atom a =>
    induction hy with
    | mix _ _ ha hb hu hv => exact mix_sink ha hb hu hv
    | atom b =>
      refine extend (fun l => Reverse ν (spin a) (spin b) l n) (fun P => ?_)
        (fun _ _ _ _ _ _ => mix_positive) hp
      exact extend (fun l => Reverse ν (spin a) (spin b) (P.map spin) l)
        (reverse_sites hν a b P) (fun _ _ _ _ _ _ => mix_negative) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal
end
