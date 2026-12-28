module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Far
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A word with up to four ordinary labels. Two specified ordinary
positions may be close. The remaining ones are incorporated in the
separated set used to choose the auxiliary displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian
open NonGaussian.Dipole.Label (Far)
open NonGaussian.NearLeg.Label (Location Layout zone rate fee price_nil price_cons
  localSites far_ne)
open NonGaussian.NearLeg.Mirror (tip tip_dist)
open NonGaussian.Bridge (fourPoint fourPoint_comm_right)
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram

structure Pattern (X Y T : List Site) (a d : Site) (r s : ℕ) : Prop where
  order : (X++Y++T).Pairwise (Far s)
  left : ∀ x ∈ X++Y++T, Far (72*r) a x
  right : ∀ x ∈ X++Y++T, Far (72*r) d x
  apart : a ≠ d

variable {X Y T P N : List Site} {a d : Site} {r s k j m : ℕ}

def center (X Y T : List Site) := {x : Site | x ∈ X++Y++T}

theorem Pattern.location (h : Pattern X Y T a d r s) (hr : 0 < r)
    (hk : 1 ≤ k) (hs : (k+2)*r ≤ s) :
    Location (center X Y T) a d (k*r) r := by
  refine ⟨hr,Nat.le_mul_of_pos_left _ hk,h.apart,?_,?_,
    fun x hx => (h.right x hx).mono (by omega)⟩
  · intro x hx y hy he
    have : Std.Symm (Far s) := ⟨fun _ _ => Far.symm⟩
    exact (h.order.set_pairwise hx hy he).mono (by rwa [← Nat.add_mul])
  intro x hx z hz _
  exact hz.boundary ((h.left _ hx).mono (by omega))

theorem Pattern.layout (h : Pattern X Y T a d r s) (hr : 0 < r)
    (hk : 1 ≤ k) (hs : (k+2)*r ≤ s) (hp : (P++N).Perm (a::d::T)) :
    Layout (h.location hr hk hs).domain X Y P N := by
  have hr' : 2*r ≤ s := (Nat.mul_le_mul_right r (by omega : 2 ≤ k+2)).trans hs
  have hn : (X++Y++T).Nodup := h.order.imp (fun ht => far_ne (by omega : 0 < s) ht)
  have hm : ∀ z ∈ P++N, ∀ x ∈ X++Y, ¬ zone r x z := by
    intro z hz x hx ht
    have hf : Far (2*r) z x := by
      rcases List.mem_cons.mp (hp.mem_iff.mp hz) with rfl|hz
      · exact (h.left _ (List.mem_append_left T hx)).mono (by omega)
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (h.right _ (List.mem_append_left T hx)).mono (by omega)
      exact ((List.pairwise_append.mp h.order).2.2 _ hx _ hz).symm.mono hr'
    exact far_ne hr (ht.boundary hf) rfl
  have hu (z) (hz : z ∈ P++N) : z ∈ (h.location hr hk hs).domain.sites := by
    rcases List.mem_cons.mp (hp.mem_iff.mp hz) with rfl|hz
    · exact .inr (.inl rfl)
    rcases List.mem_cons.mp hz with rfl|hz
    · exact .inl rfl
    exact .inr (.inr ⟨z,List.mem_append_right _ hz,.inl rfl⟩)
  have ht (x) (hx : x ∈ X++Y) : x ∈ (h.location hr hk hs).domain.centers :=
    List.mem_append_left _ hx
  have hn' : (P++N).Nodup := by
    refine hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr
      ⟨?_,(List.nodup_append.mp hn).2.1⟩⟩)
    · intro ha
      rcases List.mem_cons.mp ha with he|ha
      · exact h.apart he
      exact far_ne (by positivity : 0 < 72*r) (h.left _ (List.mem_append_right _ ha)) rfl
    exact fun hd => far_ne (by positivity : 0 < 72*r)
      (h.right _ (List.mem_append_right _ hd)) rfl
  refine ⟨(List.nodup_append.mp hn).1,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun _ hx => ht _ (List.mem_append_left _ hx)
  · exact fun _ hx _ hz => hm _ (List.mem_append_left _ hz) _ (List.mem_append_left _ hx)
  · exact fun _ hx hz => hm _ (List.mem_append_right _ hz) _ (List.mem_append_left _ hx) (.inl rfl)
  · exact fun _ hx => ht _ (List.mem_append_right _ hx)
  · exact fun _ hx _ hz => hm _ (List.mem_append_right _ hz) _ (List.mem_append_right _ hx)
  · exact fun _ hx hz => hm _ (List.mem_append_left _ hz) _ (List.mem_append_right _ hx) (.inl rfl)
  · exact fun _ hz => hu _ (List.mem_append_left _ hz)
  · exact fun _ hz => hu _ (List.mem_append_right _ hz)
  exact fun _ hz hnz => (List.nodup_append.mp hn').2.2 _ hz _ hnz rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {W : ℝ}

theorem Pattern.cost (h : Pattern X Y T a d r s) (hr : 0 < r)
    (hν : Active ν) (hp : (P++N).Perm (a::d::T)) :
    NearLeg.Label.price (fee ν r d W) P * NearLeg.Label.price (fee ν r d W) N = W * (rate ν r)^T.length := by
  have hz : NearLeg.Label.price (fee ν r d W) T = (rate ν r)^T.length := by
    have he : T.map (fee ν r d W) = T.map (fun _ => rate ν r) := by
      apply List.map_congr_left
      intro x hx
      exact ite_eq_right (far_ne (by positivity : 0 < 72*r)
        (h.right x (List.mem_append_right _ hx))).symm
    rw [NearLeg.Label.price,he,List.map_const',List.prod_replicate]
  have hh : NearLeg.Label.price (fee ν r d W) P * NearLeg.Label.price (fee ν r d W) N =
      NearLeg.Label.price (fee ν r d W) (a::d::T) := by
    simpa only [NearLeg.Label.price,List.map_append,List.prod_append] using (hp.map (fee ν r d W)).prod_eq
  rw [hh,price_cons,price_cons,hz,fee,fee,ite_eq_right h.apart,ite_eq_left rfl,
    ← mul_assoc,mul_div_cancel₀ _ (Return.Label.rate_pos hν _).ne']

def Profile (ν : ProbabilityMeasure (SpinConfiguration 2)) (m r s : ℕ) (B g C : ℝ) :=
  ∀ {X Y P N T : List Site} {a d : Site} {W : ℝ},
    Pattern X Y T a d r s → (P++N).Perm (a::d::T) →
    X.length + Y.length ≤ m → T.length ≤ 2 →
    2*X.length + P.length = 2*Y.length + N.length →
    g ≤ W → twoPoint ν (d-a) ≤ W →
      Dipole.corr ν (leftWord X Y P N) ≤
        C * (B^(X.length+Y.length) * (W * (rate ν r)^T.length))

theorem profile (m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)},
      Active ν → ∀ {j s : ℕ} {ρ Z B : ℝ},
      (k+2)*2^j ≤ s → 1 ≤ Z → Axis.Estimate ν ρ (2^j) j Z →
      Qualification.amplitude ν (2^j/4) ≤ B → NearLeg.width ν ρ j ≤ B →
      Profile ν m (2^j) s (9*B) (Z*axial ν (2^j)) C := by
  obtain ⟨C,hC,hlevel⟩ := Return.Label.uniform m 4
  obtain ⟨δ,hδ,hδ',hsmall⟩ := Return.Label.pad_lower m
  obtain ⟨k,hk,hd⟩ := Ratio.Window.drop (inv_pos.mpr hδ)
  refine ⟨k,hk,C,hC,?_⟩
  intro ν hν j s ρ Z B hs hZ he hb hw X Y P N T a d W h hp hm ht hbal hg ha
  have hr : 0 < (2:ℕ)^j := by positivity
  have hg' : axial ν (2^j) ≤ W :=
    (le_mul_of_one_le_left (hν.axial_nonneg _) hZ).trans hg
  have hn := (hν.axial_nonneg _).trans hg'
  have hloc := h.location hr hk hs
  have hmag (z : Site) (hz : z ∈ localSites (center X Y T) a (2^j)) :
      twoPoint ν (d-z) ≤ W := by
    rcases hz with rfl|⟨x,hx,hx'⟩
    · exact ha
    refine le_trans ?_ hg'
    apply hν.magnetic_order.le_axis
    rw [← dist_eq_norm]
    exact hx'.boundary ((h.right x hx).mono (by omega))
  have hfour (x : Site) (hx : x ∈ center X Y T) (u : Fin 3) :
      fourPoint ν x x d (tip (2^j) u x) ≤ B * W := by
    rw [fourPoint_comm_right,Return.Label.center hν,mul_comm B]
    have hv : (2:ℝ)^j ≤ ‖tip (2^j) u x - x‖ := by
      rw [← dist_eq_norm,tip_dist,Nat.cast_pow,Nat.cast_two]
    have hu : 8*(((2:ℕ)^j:ℕ):ℝ)+64*(2:ℝ)^j ≤ ‖d-x‖ := by
      have hh := h.right _ hx
      rw [Far] at hh
      rw [← dist_eq_norm]
      push_cast at hh ⊢
      linarith only [hh]
    exact (he _ _ hv hu).trans (mul_le_mul hg hw
      (Ratio.Window.width_pos hν ρ j).le hn)
  have hδ₀ := (inv_mul_le_iff₀ hδ).mp (hd hν _ hr)
  have he' := Return.Label.estimate hloc hν hb hn hmag hfour hδ' hδ₀ (hsmall hν)
  have hn' : P.length + N.length ≤ 4 := by
    have hl := hp.length_eq
    simp only [List.length_append,List.length_cons] at hl
    omega
  have hbound := hlevel hν he' le_rfl X Y P N hm hn' (h.layout hr hk hs hp) hbal
  unfold NearLeg.Label.Bound NearLeg.Label.cost at hbound
  rw [mul_assoc ((9*B)^(X.length+Y.length)),h.cost hr hν hp] at hbound
  exact hbound

variable {B g C : ℝ}

private theorem two_sites {Z : List Site} (h : Z.length = 2) :
    ∃ x y, Z = [x,y] :=
  ⟨_,_,List.eq_getElem_of_length_eq_two Z h⟩

theorem Profile.pair (h : Profile ν m r s B g C) (hν : Active ν) (hr : 0 < r)
    (hs : 72*r ≤ s) (hg : axial ν r ≤ g)
    (ho : (X++Y++(P++N)).Pairwise (Far s))
    (hm : X.length + Y.length ≤ m) (ht : P.length + N.length = 2)
    (hb : 2*X.length+P.length = 2*Y.length+N.length) :
    Dipole.corr ν (leftWord X Y P N) ≤ C * B^(X.length+Y.length) * g := by
  obtain ⟨a,d,he⟩ := two_sites (Z := P++N) (by rwa [List.length_append])
  rw [he] at ho
  obtain ⟨ho,hu,hv⟩ := List.pairwise_append.mp ho
  have had := (List.pairwise_cons.mp hu).1 _ List.mem_cons_self
  have hp : Pattern X Y [] a d r s := by
    refine ⟨by simpa,?_,?_,far_ne (by omega : 0 < s) had⟩
    · intro x hx
      rw [List.append_nil] at hx
      exact (hv _ hx _ List.mem_cons_self).symm.mono hs
    intro x hx
    rw [List.append_nil] at hx
    exact (hv _ hx _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm.mono hs
  have hh : twoPoint ν (d-a) ≤ g := by
    refine le_trans ?_ hg
    apply hν.magnetic_order.le_axis
    rw [← dist_eq_norm]
    exact had.symm.mono (by omega)
  have hi := h hp (show (P++N).Perm [a,d] from by rw [he])
    hm (by simp) hb le_rfl hh
  simpa only [List.length_nil,pow_zero,mul_one,mul_assoc] using hi

theorem Profile.extra (h : Profile ν m r s B g C) (hν : Active ν) (hr : 0 < r)
    (hs : 72*r ≤ s) (hg : axial ν r ≤ g)
    (ho : (X++Y++(P++N)).Pairwise (Far s))
    (hl : ∀ x ∈ X++Y++(P++N), Far (72*r) a x)
    (hd : ∀ x ∈ X++Y++(P++N), Far (72*r) d x)
    (hm : X.length + Y.length ≤ m) (ht : P.length + N.length = 2)
    (hb : 2*X.length+P.length = 2*Y.length+N.length) :
    Dipole.corr ν (leftWord X Y (P++[a]) (N++[d])) ≤
      C * B^(X.length+Y.length) * g * (g + twoPoint ν (d-a)) := by
  have h0 := (hν.axial_nonneg _).trans hg
  by_cases he : a = d
  · subst a
    have hu : twoPoint ν (d-d) = 1 := by
      rw [← hν.corr_dipole,div_self',Dipole.corr_one]
    have he' : leftWord X Y (P++[d]) (N++[d]) = leftWord X Y P N := by
      rw [leftWord,leftWord,labels_join,labels_join,← mul_assoc,mul_div_mul_right_eq_div]
    rw [he',hu]
    have hi := h.pair hν hr hs hg ho hm ht hb
    exact hi.trans (le_mul_of_one_le_right ((hν.corr_nonneg _).trans hi)
      (le_add_of_nonneg_left h0))
  have hp : Pattern X Y (P++N) a d r s := ⟨ho,hl,hd,he⟩
  have hperm : ((P++[a])++(N++[d])).Perm (a::d::(P++N)) :=
    ((List.perm_append_singleton _ _).append (List.perm_append_singleton _ _)).trans
      (List.perm_middle.cons _)
  have hl' : (P++N).length = 2 := by rwa [List.length_append]
  have hn := hν.twoPoint_nonneg (d-a)
  have hi := h hp hperm hm hl'.le (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (le_add_of_nonneg_right hn) (le_add_of_nonneg_left h0)
  rw [hl',Return.Label.rate_sq hν] at hi
  have h' : 0 ≤ C * B^(X.length+Y.length) := by
    have hz : 0 < (g+twoPoint ν (d-a)) * axial ν r :=
      mul_pos (add_pos_of_pos_of_nonneg ((hν.axial_pos r).trans_le hg) hn) (hν.axial_pos r)
    rw [← mul_assoc] at hi
    exact nonneg_of_mul_nonneg_left ((hν.corr_nonneg _).trans hi) hz
  refine hi.trans ?_
  rw [← mul_assoc C]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg (add_nonneg h0 hn)) h').trans_eq (by ring)

/-- The unselected pair is the unique pair allowed to stay close. -/
def Outside (ν : ProbabilityMeasure (SpinConfiguration 2)) (g : ℝ) (s : ℕ)
    (L W N : List Site) (H : ℝ) : Prop :=
  (W=[] ∧ N=[] ∧ H=1) ∨
  ∃ a d, W=[a] ∧ N=[d] ∧ (∀ x ∈ L, Far s a x ∧ Far s d x) ∧ H=(g+twoPoint ν (d-a))/g

theorem Stock.spread {U V : List Site} (h : Stock U V)
    (hp : U.Pairwise (Far s)) : V.Pairwise (Far s) := by
  obtain ⟨R,hr⟩ := h
  exact (List.pairwise_append.mp (hr.pairwise hp Far.symm)).1

private theorem shuffle {U A J E F : List Site}
    (hx : X.Perm (A++E)) (hu : U.Perm (J++F)) :
    Stock (X++Y++U) (E++Y++(A++J)) := by
  have ht : (X++Y).Perm (E++Y++A) := by
    exact (hx.append_right Y).trans (by rw [List.append_assoc];exact List.perm_append_comm)
  have h := ((Stock.refl _).perm ht).append ((Stock.left J F).perm hu)
  rwa [List.append_assoc (E++Y)] at h

theorem Profile.words {U A E J F W M V : List Site} {H : ℝ}
    (h : Profile ν m r s B g C) (hν : Active ν) (hr : 0 < r) (hs : 72*r ≤ s)
    (hg : axial ν r ≤ g) (ho : (X++Y++U).Pairwise (Far s))
    (he : Outside ν g s (X++Y++U) W N H)
    (hm : X.length+Y.length ≤ m) (hb : X.length = Y.length+1)
    (hx : X.Perm (A++E)) (hu : U.Perm (J++F)) (hw : W.Perm (M++V))
    (hc : A.length+J.length+M.length = 2) :
    Dipole.corr ν (leftWord E Y (A++V) (J++N)) ≤
      C * B^(E.length+Y.length) * g^(1+V.length) * (if M=[] then H else 1) := by
  have hh := shuffle (Y := Y) hx hu
  have ho' := hh.spread ho
  have hl := hx.length_eq
  rw [List.length_append] at hl
  have hm' : E.length+Y.length ≤ m := by omega
  rcases he with ⟨rfl,rfl,rfl⟩|⟨a,d,rfl,rfl,he,rfl⟩
  · have hv : M++V = [] := List.perm_nil.mp hw.symm
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hv
    rw [List.length_nil] at hc
    simp only [List.append_nil,List.length_nil,Nat.add_zero,pow_one,ite_self,mul_one]
    exact h.pair hν hr hs hg ho' hm' (by omega) (by omega)
  rcases List.append_eq_singleton_iff.mp hw.symm.eq_singleton with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [List.length_nil] at hc
    have hi := h.extra hν hr hs hg ho' (a := a) (d := d)
      (fun x hz => (he _ (hh.mem hz)).1.mono hs)
      (fun x hz => (he _ (hh.mem hz)).2.mono hs) hm' (by omega) (by omega)
    have hg' := (hν.axial_pos _).trans_le hg
    refine hi.trans_eq ?_
    simp only [List.length_cons,List.length_nil,Nat.zero_add,ite_true]
    field_simp
    ring
  have hj : (E++Y++(A++(J++[d]))).Pairwise (Far s) := by
    rw [← List.append_assoc A J,← List.append_assoc]
    refine List.pairwise_append.mpr ⟨ho',by simp,?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact (he _ (hh.mem hx)).2.symm
  simp only [List.length_cons,List.length_nil] at hc
  simp only [List.append_nil,List.length_nil,Nat.add_zero,pow_one,List.cons_ne_nil,
    ite_false,mul_one]
  exact h.pair hν hr hs hg hj hm' (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,List.length_cons,List.length_nil];omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
