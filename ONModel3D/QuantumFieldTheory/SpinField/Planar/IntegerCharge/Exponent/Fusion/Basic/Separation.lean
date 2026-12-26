module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Tags
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Meet

/-! Split positions stay distinct under simultaneous changes of the
centers and the displacements. Only the two legs with the same
limiting center need the puncture in the displacement filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open scoped Topology

variable {n m : ℕ} {w : Word}

private theorem distinct {ι : Type*} {L : Filter ι} {x y : ι → Point 2} {a b : Point 2}
    (hx : Tendsto x L (𝓝 a)) (hy : Tendsto y L (𝓝 b)) (h : a ≠ b) :
    ∀ᶠ i in L, x i ≠ y i := by
  simpa only [sub_ne_zero] using (hx.sub hy).eventually_ne (sub_ne_zero.mpr h)

private theorem injective_limit {ι : Type*} {L : Filter ι} {x : ι → Config 2 n} {v : Config 2 n}
    (hx : Tendsto x L (𝓝 v)) (hv : Function.Injective v) :
    ∀ᶠ a in L, Function.Injective (x a) := by
  change ∀ᶠ a in L, ∀ ⦃i j⦄, x a i = x a j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have ht := tendsto_pi_nhds.mp hx
  exact (distinct (ht i) (ht j) (hv.ne hij)).mono fun _ h he => (h he).elim

theorem split_local {p : Fin n → Sign} {q : Fin m → Sign} {u : Config 2 n × Config 2 m}
    (hu : (Word.mk n m p q u.1 u.2).Separated) :
    ∀ᶠ a in (𝓝 u) ×ˢ (shrinking m), ((Word.mk n m p q a.1.1 a.1.2).split a.2).Separated := by
  let L := (𝓝 u) ×ˢ (shrinking m)
  have hx : Tendsto (fun a => a.1.1) L (𝓝 u.1) := (continuous_fst.tendsto u).comp tendsto_fst
  have hy : Tendsto (fun a => a.1.2) L (𝓝 u.2) := (continuous_snd.tendsto u).comp tendsto_fst
  have hz : Tendsto (fun a => a.1.2 + a.2) L (𝓝 u.2) := by
    simpa only [Function.comp_def,id_eq,add_zero] using
      hy.add ((shrinking_zero m).comp (tendsto_snd : Tendsto Prod.snd L (shrinking m)))
  have hb : Tendsto (fun a => Fin.append a.1.1 a.1.2) L (𝓝 (Fin.append u.1 u.2)) := by
    rw [tendsto_pi_nhds]
    simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right]
    exact ⟨tendsto_pi_nhds.mp hx,tendsto_pi_nhds.mp hy⟩
  have hi : Function.Injective (Fin.append u.1 u.2) := hu
  have hcross : ∀ᶠ a in L, ∀ i j, Fin.append a.1.1 a.1.2 i ≠ (a.1.2 + a.2) j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = Fin.natAdd n j
    · subst i
      filter_upwards [tendsto_snd.eventually (shrinking_event m)] with a ha
      rw [Fin.append_right, Pi.add_apply]
      exact fun h => ha j (add_eq_left.mp h.symm)
    apply distinct (tendsto_pi_nhds.mp hb i) (tendsto_pi_nhds.mp hz j)
    simpa only [Fin.append_right] using hi.ne he
  filter_upwards [injective_limit hb hi,
    injective_limit hz (Fin.append_injective_iff.mp hi).2.1,hcross] with a h₁ h₂ h₃
  exact separated_spin (Fin.append_injective_iff.mpr ⟨h₁,h₂,h₃⟩)

theorem split_separated (hw : w.Separated) :
    ∀ᶠ h in shrinking w.m, (w.split h).Separated :=
  (tendsto_const_nhds.prodMk tendsto_id).eventually
    (split_local (u := (w.x,w.y)) (p := w.p) (q := w.q) hw)

theorem emit_nodup (hw : w.Separated) :
    ∀ᶠ h in shrinking w.m, (support (emit w h)).Nodup := by
  filter_upwards [split_separated hw] with h hh
  rw [support_emit,Multiset.coe_nodup,List.nodup_ofFn]
  exact (Fin.append_injective_iff.mp hh).1

theorem split_positive (hw : w.Positive) :
    ∀ᶠ h in shrinking w.m, (w.split h).Positive := by
  have hs : Tendsto (fun h => w.y + h) (shrinking w.m) (𝓝 w.y) := by
    simpa only [id_eq,add_zero] using (shrinking_zero w.m).const_add w.y
  have hp : ∀ᶠ h in shrinking w.m, ∀ j, 0 < (w.y + h) j 0 := by
    refine eventually_all.mpr fun j => ?_
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs j) 0).eventually_const_lt (hw.2.2 j)
  filter_upwards [split_separated hw.1,hp] with h hh ht
  refine ⟨hh,?_,fun j => Fin.elim0 j⟩
  change ∀ i, 0 < Fin.append (Fin.append w.x w.y) (w.y + h) i 0
  simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right]
  exact ⟨⟨hw.2.1,hw.2.2⟩,ht⟩

theorem emit_positive (hw : w.Positive) :
    ∀ᶠ h in shrinking w.m, ∀ x ∈ support (emit w h), 0 < x 0 := by
  filter_upwards [split_positive hw] with h hh x hx
  rw [support_emit,Multiset.mem_coe,List.mem_ofFn] at hx
  obtain ⟨i,rfl⟩ := hx
  exact hh.2.1 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
