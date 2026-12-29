module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Exchange.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Locate

/-! Extend the ordered exchange relation one local slot at a time and finally extend the exterior slot. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Critical.Vacuum QFTInfra.WightmanAxiom
open Projection.Inversion (region future)
open scoped ComplexConjugate

variable {W : JointDistribution 2 (Fin 2)} {δ : ℂ}

theorem exchange_local_of_slots
    (hlocal : ∀ i : Fin 2, ∀ f : Window 2, HasCompactSupport ⇑f → tsupport ⇑f ⊆ region →
      ∀ L : Window 2 →L[ℂ] ℂ, (∀ n p, (⟨i,n,p⟩ : Letter).Local →
        L (⟨i,n,p⟩ : Letter).entry.2 = 0) → L f = 0)
    (u : JointField.Letter 2 (Fin 2))
    (h : ∀ p : List Letter, (∀ b ∈ p, b.Local) →
      δ * moment W (p.map Letter.entry ++ [u]) = conj δ * moment W (u :: p.map Letter.entry)) :
    ∀ w : Word 2 (Fin 2), JointField.IsLocalWord region w →
      δ * moment W (w ++ [u]) = conj δ * moment W (u :: w) := by
  have hword (w : Word 2 (Fin 2)) : JointField.IsLocalWord region w →
      ∀ p : List Letter, (∀ b ∈ p, b.Local) →
        δ * moment W ((p.map Letter.entry ++ w) ++ [u]) =
          conj δ * moment W (u :: (p.map Letter.entry ++ w)) := by
    induction w with
    | nil =>
      intro _ p hp
      simpa only [List.append_nil] using h p hp
    | cons b w ih =>
      intro hw p hp
      have hb := hw b List.mem_cons_self
      have ht : JointField.IsLocalWord region w :=
        fun a ha => hw a (List.mem_cons_of_mem b ha)
      let L := exchangeSlot W δ (p.map Letter.entry) w b.1 u
      have hL : L b.2 = 0 := hlocal b.1 b.2 hb.1 hb.2 L fun n z hz => by
        let v : Letter := ⟨b.1,n,z⟩
        have hp' : ∀ d ∈ p ++ [v], d.Local := by
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact hp d hd
          · rcases List.mem_singleton.mp hd with rfl
            exact hz
        have hh := ih ht (p ++ [v]) hp'
        have he : (p ++ [v]).map Letter.entry ++ w =
            p.map Letter.entry ++ (b.1,v.entry.2) :: w := by
          rw [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
          rfl
        rw [he] at hh
        change exchangeSlot W δ (p.map Letter.entry) w b.1 u v.entry.2 = 0
        rw [exchangeSlot_apply]
        exact sub_eq_zero.mpr hh
      change exchangeSlot W δ (p.map Letter.entry) w b.1 u b.2 = 0 at hL
      rw [exchangeSlot_apply] at hL
      exact sub_eq_zero.mp hL
  intro w hw
  simpa only [List.map_nil,List.nil_append] using hword w hw [] (by simp)

theorem exchange_of_slots
    (hlocal : ∀ i : Fin 2, ∀ f : Window 2, HasCompactSupport ⇑f → tsupport ⇑f ⊆ region →
      ∀ L : Window 2 →L[ℂ] ℂ, (∀ n p, (⟨i,n,p⟩ : Letter).Local →
        L (⟨i,n,p⟩ : Letter).entry.2 = 0) → L f = 0)
    (hfuture : ∀ f : Window 2, HasCompactSupport ⇑f → tsupport ⇑f ⊆ future →
      ∀ L : Window 2 →L[ℂ] ℂ, (∀ n p, Projection.Inside future (⟨0,n,p⟩ : Letter).test →
        L (⟨0,n,p⟩ : Letter).entry.2 = 0) → L f = 0)
    (h : ∀ w : List Letter, (∀ b ∈ w, b.Local) → ∀ a : Letter,
      a.color = 0 → Projection.Inside future a.test →
      δ * moment W (w.map Letter.entry ++ [a.entry]) = conj δ * moment W (a.entry :: w.map Letter.entry)) :
    ∀ w : Word 2 (Fin 2), JointField.IsLocalWord region w →
      ∀ f : RealTest, Projection.Inside future f →
        δ * moment W (w ++ [(0,JointField.complexify f)]) =
          conj δ * moment W ((0,JointField.complexify f) :: w) := by
  intro w hw f hf
  have hs : tsupport ⇑(JointField.complexify f) ⊆ tsupport ⇑f :=
    tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f
  have hc : HasCompactSupport ⇑(JointField.complexify f) :=
    hf.1.of_isClosed_subset (isClosed_tsupport _) hs
  let L := exchangeExterior W δ w (0 : Fin 2)
  have hL := hfuture (JointField.complexify f) hc (hs.trans hf.2) L (fun n p hp => by
    let a : Letter := ⟨0,n,p⟩
    have he := exchange_local_of_slots hlocal a.entry (fun v hv => h v hv a rfl hp) w hw
    change exchangeExterior W δ w 0 a.entry.2 = 0
    rw [exchangeExterior_apply]
    exact sub_eq_zero.mpr he)
  change exchangeExterior W δ w 0 (JointField.complexify f) = 0 at hL
  rw [exchangeExterior_apply] at hL
  exact sub_eq_zero.mp hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
