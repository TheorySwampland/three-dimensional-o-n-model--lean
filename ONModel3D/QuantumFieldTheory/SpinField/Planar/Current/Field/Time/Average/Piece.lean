module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Term
import Mathlib.Tactic.Positivity

/-! Total weights of individual components, classified by the number
of ordinary ends. The vacuum weight keeps its endpoint dependence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average Trail Component
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {G : List V → Prop} {m k : ℕ}
    {D : Finset Site} {P : Site → V} {z y : V} {B C : ℝ}

def path (R : Rotor V E) (y z : V) (L : List V) :=
  between (erase R) y L z (partition (erase R)) full / (erase R).Z 1

omit [DecidableEq V] [Fintype V] in
theorem Packed.integral (μ : Weight V →ₗ[ℝ] ℝ) (hμ : Monotone μ)
    (P : Site → V) (D : Finset Site) (k : ℕ) :
    Packed D P k (fun L c => c ≤ μ (L.map time).prod) (moment μ P D k) := by
  refine ⟨fun x => μ ((marks P x).map time).prod,
    fun _ => (map_zero μ).ge.trans (hμ (Vacuum.time_prod _)),fun _ _ h => h,?_⟩
  rw [← map_sum,marks_sum,moment]
where
  marks_sum : (∑ x : Fin k → ↥D, ((marks P x).map time).prod) = duration D P ^ k :=
    Vacuum.tuple_sum P D k

theorem Piece.closed (hb : 0 ≤ B)
    (hcycle : ∀ L, G L → L.length = k → ∀ A B' : List V,
      L.Perm (A ++ B') → A.length = B'.length → value (erase R) A B' [] [] ≤ B)
    (hf : moment (expectation R) P D k ≤ C) :
    Packed D P k (Piece R G []) ((D.card:ℝ)^k * B + C) := by
  have hu : Packed D P k (fun _ c => c ≤ B) ((D.card:ℝ)^k * B) :=
    .const hb (fun _ _ _ h => h)
  have hh := (Packed.integral _ (expectation_mono R) P D k).mono hf
  refine (hu.or hh).weaken ?_
  rintro L c hl ⟨hG,A,B',u,v,hp,hn,hg⟩
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hn.nil_eq.symm
  refine ⟨c,?_,le_rfl⟩
  rcases hg with ⟨_,he,rfl⟩|⟨x,y,l,he,_⟩|⟨x,l,he,_⟩|⟨_,x,l,he,rfl⟩
  · exact .inl (hcycle L hG hl A B' hp he)
  · exact False.elim (List.not_perm_nil_cons x [y] he)
  · exact False.elim (List.not_perm_nil_cons x [] he)
  · exact .inr (Mark.field_le_of_perm R x (hp.trans he).symm)

theorem Piece.one (hf : moment (Mark.fromSite R y) P D k ≤ B) :
    Packed D P k (Piece R G [y]) B := by
  refine ((Packed.integral _ (Mark.fromSite_mono R y) P D k).mono hf).weaken ?_
  rintro L c _ ⟨_,A,B',u,v,hp,hn,hg⟩
  refine ⟨c,?_,le_rfl⟩
  rcases hg with ⟨he,_⟩|⟨x,z,l,he,_⟩|⟨x,l,he,hl,rfl⟩|⟨he,_⟩
  · exact False.elim (List.cons_ne_nil _ _ (hn.singleton_eq.trans he))
  · have := (hn.trans he).length_eq
    simp at this
  · have hx := List.singleton_perm_singleton.mp (hn.trans he)
    subst x
    exact Mark.site_le_of_perm R y (hp.trans hl).symm
  · exact False.elim (List.cons_ne_nil _ _ (hn.singleton_eq.trans he))

theorem Piece.two (h : (∑ x : Fin k → ↥D, path R y z (marks P x)) ≤ B) :
    Packed D P k (Piece R G [y,z]) ((k.factorial:ℝ) * B) := by
  have ht : Packed D P k (fun L c => c = path R y z L) B :=
    ⟨_,fun _ => div_nonneg
      (Vacuum.between_nonneg _ _ _ _ (partition_nonneg (erase R)) full) ((erase R).Z_pos 1).le,
      fun _ _ e => e.le,h⟩
  refine ht.perm.weaken ?_
  rintro L c _ ⟨_,A,B',u,v,hp,hn,hg⟩
  refine ⟨c,?_,le_rfl⟩
  rcases hg with ⟨he,_⟩|⟨x,w,l,he,hl,rfl⟩|⟨x,l,he,_⟩|⟨he,_⟩
  · rw [he] at hn
    simp at hn
  · rcases List.perm_pair.mp (hn.trans he) with he'|he'
    · obtain ⟨rfl,rfl⟩ := by simpa using he'
      exact ⟨l,hp.trans hl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := by simpa using he'
      refine ⟨l.reverse,(hp.trans hl).trans (List.reverse_perm l).symm,?_⟩
      rw [path,Vacuum.between_reverse]
  · have := (hn.trans he).length_eq
    simp at this
  · rw [he] at hn
    simp at hn

theorem Row.empty (h : Row R G [] [] B) : B = 1 := by
  obtain ⟨_,X,Y,p,n,hx,hn,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hx.nil_eq.symm
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hn.nil_eq.symm
  apply mul_left_cancel₀ (R.Z_pos 1).ne'
  rw [← row_full,row_empty,partition_apply,mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
