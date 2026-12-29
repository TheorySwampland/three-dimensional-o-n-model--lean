module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Terminal

/-! Pin a finite set of blocks to given values. The pinned blocks
always agree, so an exploration never starts or continues there.
All remaining updates are those of the original world. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Probe
open Stress.Fixed.Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω] {V U : Finset Site}

/-- Overwrite the blocks of D by values which do not depend on the state. -/
structure Overwrites (P : World Ω V) (D : Finset Site) (o : Ω → Ω) : Prop where
  measurable : Measurable o
  outside : ∀ x, ∀ u ∉ D, P.agree u (o x) x
  inside : ∀ x y, ∀ u ∈ D, P.agree u (o x) (o y)

variable {P : World Ω V} {D : Finset Site} {o : Ω → Ω}

theorem Overwrites.agree (h : Overwrites P D o) {u : Site} {x y : Ω}
    (hu : u ∈ D ∨ P.agree u x y) : P.agree u (o x) (o y) := by
  by_cases hd : u ∈ D
  · exact h.inside x y u hd
  · exact (P.equiv u).trans (h.outside x u hd)
      ((P.equiv u).trans (hu.resolve_left hd) ((P.equiv u).symm (h.outside y u hd)))

open scoped Classical

theorem Overwrites.fixed (h : Overwrites P D o) (W : Finset Site) (x : Ω) :
    ∀ᵐ z ∂(P.law (W \ D) (o x)).toMeasure, ∀ u, P.agree u (o z) z := by
  filter_upwards [P.stay (W \ D) (o x)] with z hz u
  by_cases hd : u ∈ D
  · exact (P.equiv u).trans (h.inside z x u hd)
      ((P.equiv u).symm (hz u fun h => (Finset.mem_sdiff.mp h).2 hd))
  · exact h.outside z u hd

def pinned (P : World Ω V) (h : Overwrites P D o) (hU : U \ D ⊆ V) : World Ω U where
  agree u x y := u ∈ D ∨ P.agree u x y
  equiv u := ⟨fun x => .inr ((P.equiv u).refl x),fun h => h.imp_right (P.equiv u).symm,
    fun h k => h.elim .inl fun h => k.imp_right ((P.equiv u).trans h)⟩
  write u x y := if u ∈ D then x else P.write u x y
  measurable u x := by
    by_cases hu : u ∈ D
    · simpa only [ite_eq_left hu] using measurable_const
    · simpa only [ite_eq_right hu] using P.measurable u x
  same u x y := by
    by_cases hu : u ∈ D
    · exact .inl hu
    · exact .inr (by simpa only [ite_eq_right hu] using P.same u x y)
  other u x y z hz := by
    by_cases hu : u ∈ D
    · exact .inr (by simpa only [ite_eq_left hu] using (P.equiv z).refl x)
    · exact .inr (by simpa only [ite_eq_right hu] using P.other u x y z hz)
  depends u x y z hy := by
    by_cases hu : u ∈ D
    · simp only [ite_eq_left hu]
    · simpa only [ite_eq_right hu] using P.depends u x y z (hy.resolve_left hu)
  law W x := P.law (W \ D) (o x)
  stay W x := (P.stay (W \ D) (o x)).mono fun y hy u hu => by
    by_cases hd : u ∈ D
    · exact .inl hd
    · exact .inr ((P.equiv u).trans (hy u fun h => hu (Finset.mem_sdiff.mp h).1) (h.outside x u hd))
  congr {W x y} hx := P.congr fun u hu => h.agree (by
    by_cases hd : u ∈ D
    · exact .inl hd
    · exact hx u fun hw => hu (Finset.mem_sdiff.mpr ⟨hw,hd⟩))
  test W {f A} hf := (P.test (W \ D) hf).comp h.measurable
  tower {W Z} hw x {f A} hf := by
    refine (integral_congr_ae ?_).trans (P.tower (Finset.sdiff_subset_sdiff hw le_rfl) (o x) hf)
    filter_upwards [h.fixed Z x] with y hy
    exact congrArg (fun p : ProbabilityMeasure Ω => ∫ z, f z ∂p.toMeasure) (P.congr fun u _ => hy u)
  boundary {W x y} hx {f A} hf hW := by
    refine P.boundary (fun u hu hn => h.agree ?_) hf fun z w hz => hW z w fun u hu => ?_
    · by_cases hd : u ∈ D
      · exact .inl hd
      · refine hx u (fun hw => hu (Finset.mem_sdiff.mpr ⟨hw,hd⟩)) ?_
        exact hn.imp fun v hv => ⟨(Finset.mem_sdiff.mp hv.1).1,hv.2⟩
    · by_cases hd : u ∈ D
      · exact .inl hd
      · exact .inr (hz u (Finset.mem_sdiff.mpr ⟨hu,hd⟩))
  score u x := if u ∈ D then 0 else P.score u (o x)
  managed u := by
    by_cases hu : u ∈ D
    · simp only [ite_eq_left hu]
      exact ⟨measurable_const,fun _ => by norm_num⟩
    · simp only [ite_eq_right hu]
      exact (P.managed u).comp h.measurable
  positive u x := by
    split
    · exact le_rfl
    · exact P.positive u (o x)
  known u x y hx := by
    by_cases hu : u ∈ D
    · simp only [ite_eq_left hu]
    · simpa only [ite_eq_right hu] using P.known u (o x) (o y) fun v hv => h.agree (hx v hv)
  probe {v W x y} hv hW hx {g B} hg hu := by
    by_cases hd : v ∈ D
    · simp only [ite_eq_left hd,integral_zero,add_zero,mul_zero]
      have hc (z) : g z = g x := hu z x (.inl hd)
      simp only [hc,integral_const,probReal_univ,sub_self,le_refl]
    · simp only [ite_eq_right hd]
      have hs (x : Ω) : (∫ z, P.score v (o z) ∂(P.law (W \ D) (o x)).toMeasure) =
          ∫ z, P.score v z ∂(P.law (W \ D) (o x)).toMeasure :=
        integral_congr_ae ((h.fixed W x).mono fun z hz => P.known v (o z) z fun u _ => hz u)
      rw [hs x,hs y]
      refine P.probe (hU (Finset.mem_sdiff.mpr ⟨hv,hd⟩)) (Finset.mem_sdiff.mpr ⟨hW,hd⟩)
        (fun u hu hn => h.agree ?_) hg fun z w hz => hu z w (.inr hz)
      by_cases hw : u ∈ D
      · exact .inl hw
      · exact hx u (fun h => hu (Finset.mem_sdiff.mpr ⟨h,hw⟩)) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
