module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Full

/-! Separated words whose two simple labels both lie at the marks. In the full lattice two centres,
a centre and a shifted centre, or two shifted centres cost one amplitude for every remaining double
label and one axial value for a pair of simple labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge.Arm Relative Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (Far label_remove atSites doubles)
open Encounter
open NearLeg.Label (Location Layout zone far_ne Bound value price_cons price_nil rate rate_sq)
open NearLeg.Mirror (tip tip_dist)
open Qualification (amplitude)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : List Site} {t z z' : Site} {m D r : ℕ} {C : ℝ}

section
variable (s : Spaced (X++Y) t (D*r) r)
include s

theorem zone_unique {x y u : Site} (hx : x ∈ X++Y) (hy : y ∈ X++Y) (hu : zone r x u) (hv : zone r y u) :
    x = y :=
  Classical.byContradiction fun he => far_ne (s.pos.trans_le s.le)
    (zone.cross hu hv (s.apart hx hy he)) rfl

theorem tip_center {x y : Site} (hx : x ∈ X++Y) (hy : y ∈ X++Y) : tip r 0 x ≠ y := by
  intro he
  have := zone_unique s hx hy (.inr ⟨0,he.symm⟩) (.inl rfl)
  subst this
  exact far_ne s.pos (show Far r (tip r 0 x) x from (tip_dist ..).ge) he

/-- The general bound with the centres and their shifts as possible simple labels. -/
theorem word_level (h : Full ν m D C) (hz : z ∈ X) {T S P N : List Site} (hn : T.length + S.length ≤ m)
    (hp : P.length + N.length ≤ 2) (hc : 2*T.length + P.length = 2*S.length + N.length)
    (hT : ∀ x ∈ T, x ∈ X++Y) (hS : ∀ x ∈ S, x ∈ X++Y) (hd : (T++S).Nodup)
    (hP : ∀ u ∈ P, (∃ x ∈ X++Y, zone r x u) ∧ (∀ x ∈ T, ¬ zone r x u) ∧ u ∉ S ∧ u ∉ N)
    (hN : ∀ u ∈ N, (∃ x ∈ X++Y, zone r x u) ∧ (∀ x ∈ S, ¬ zone r x u) ∧ u ∉ T) :
    atSites ν (doubles T S) P N ≤ C * ((72 * amplitude ν (r/4))^(T.length + S.length) *
      NearLeg.Label.price (fun _ => rate ν r) P * NearLeg.Label.price (fun _ => rate ν r) N) := by
  have hz' := List.mem_append_left Y hz
  have g := s.location hz' (.inl (rfl : z = z))
  refine h r g ((s.last _ hz').mono (by omega)) le_rfl T S P N hn hp ⟨hd,⟨hT,?_,?_⟩,⟨hS,?_,?_⟩,?_,?_,?_⟩ hc
  · exact fun x hx u hu => (hP u hu).2.1 x hx
  · exact fun x hx hu => (hN x hu).2.2 hx
  · exact fun x hx u hu => (hN u hu).2.1 x hx
  · exact fun x hx hu => (hP x hu).2.2.1 hx
  · exact fun u hu => .inr (.inr (hP u hu).1)
  · exact fun u hu => .inr (.inr (hN u hu).1)
  · exact fun u hu => (hP u hu).2.2.2
end

variable (hν : IsFreeBoundaryState betaChi ν) (h : Full ν m D C) (s : Spaced (X++Y) t (D*r) r)
  (hm : X.length + Y.length = m) (hb : X.length = Y.length+1)
include hν h s hm hb

theorem centre_centre (hC : 1 ≤ C) (hz : z ∈ X) (hz' : z' ∈ X) : Dipole.corr ν (Weak.source X Y z' z) ≤
    C * ((72 * amplitude ν (r/4))^(m-1) + (72 * amplitude ν (r/4))^(m-2) * axial ν r) := by
  have hV : 0 ≤ 72 * amplitude ν (r/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hg := Threshold.axial_nonneg hν r
  obtain ⟨T,hT⟩ := remove hz
  have hl := hT.length_eq
  rw [List.length_cons] at hl
  have hd := (hT.append_right Y).nodup_iff.mp s.nodup
  have hd' := List.nodup_cons.mp hd
  have hTX (x) (hx : x ∈ T) : x ∈ X++Y := List.mem_append_left Y (hT.mem_iff.mpr (List.mem_cons_of_mem _ hx))
  have hYX (x) (hx : x ∈ Y) : x ∈ X++Y := List.mem_append_right X hx
  have hzX := List.mem_append_left Y hz
  have hzX' := List.mem_append_left Y hz'
  rcases eq_or_ne z' z with rfl | hne
  · have hs := word_level s h hz (T := T) (S := Y) (P := []) (N := []) (by omega) (by simp)
      (by simp; omega) hTX hYX hd'.2 (by simp) (by simp)
    simp only [atSites,doubles,labels_nil,mul_one,div_one,price_nil] at hs
    rw [show T.length + Y.length = m-1 by omega] at hs
    refine le_trans (le_of_eq ?_) (hs.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by linarith)))
    rw [Weak.source,label_remove hT]
    congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  · have hzT : z' ∈ T := by
      rcases List.mem_cons.mp (hT.mem_iff.mp hz') with h' | h'
      · exact (hne h').elim
      · exact h'
    obtain ⟨R,hR⟩ := remove hzT
    have hlR := hR.length_eq
    rw [List.length_cons] at hlR
    have hdR := (hR.append_right Y).nodup_iff.mp hd'.2
    have hdR' := List.nodup_cons.mp hdR
    have hRT (x) (hx : x ∈ R) : x ∈ T := hR.mem_iff.mpr (List.mem_cons_of_mem _ hx)
    have hnz : z ∉ T ∧ z ∉ Y := by simpa [not_or] using hd'.1
    have hnz' : z' ∉ R ∧ z' ∉ Y := by simpa [not_or] using hdR'.1
    have hs := word_level s h hz (T := R) (S := Y) (P := [z',z]) (N := []) (by omega) (by simp)
      (by simp; omega) (fun x hx => hTX x (hRT x hx)) hYX hdR'.2 (fun u hu => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨⟨u,hzX',.inl rfl⟩,fun x hx hxu => hnz'.1 (zone_unique s (hTX x (hRT x hx)) hzX' hxu
            (.inl rfl) ▸ hx),hnz'.2,by simp⟩
        · exact ⟨⟨u,hzX,.inl rfl⟩,fun x hx hxu => hnz.1 (zone_unique s (hTX x (hRT x hx)) hzX hxu
            (.inl rfl) ▸ hRT x hx),hnz.2,by simp⟩) (by simp)
    simp only [atSites,doubles,labels_cons,labels_nil,mul_one,div_one,price_nil,price_cons] at hs
    rw [show R.length + Y.length = m-2 by omega,← sq,rate_sq hν] at hs
    refine le_trans (le_of_eq ?_) (hs.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by linarith)))
    rw [Weak.source,label_remove hT,label_remove hR]
    congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel

theorem shift_centre (hz : z ∈ X) (hz' : z' ∈ X) : Dipole.corr ν (Weak.source X Y (tip r 0 z') z) ≤
    C * (72 * amplitude ν (r/4))^(m-1) * axial ν r := by
  obtain ⟨T,hT⟩ := remove hz
  have hl := hT.length_eq
  rw [List.length_cons] at hl
  have hd := (hT.append_right Y).nodup_iff.mp s.nodup
  have hd' := List.nodup_cons.mp hd
  have hTX (x) (hx : x ∈ T) : x ∈ X++Y := List.mem_append_left Y (hT.mem_iff.mpr (List.mem_cons_of_mem _ hx))
  have hYX (x) (hx : x ∈ Y) : x ∈ X++Y := List.mem_append_right X hx
  have hzX := List.mem_append_left Y hz
  have hzX' := List.mem_append_left Y hz'
  have hnz : z ∉ T ∧ z ∉ Y := by simpa [not_or] using hd'.1
  have hY : z' ∉ Y := fun hy => (List.nodup_append.mp s.nodup).2.2 _ hz' _ hy rfl
  have hs := word_level s h hz (T := T) (S := Y) (P := [z]) (N := [tip r 0 z']) (by omega) (by simp)
    (by simp; omega) hTX hYX hd'.2 (fun u hu => by
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨⟨u,hzX,.inl rfl⟩,fun x hx hxu => hnz.1 (zone_unique s (hTX x hx) hzX hxu (.inl rfl) ▸ hx),
        hnz.2,fun he => tip_center s hzX' hzX (List.mem_singleton.mp he).symm⟩) (fun u hu => by
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨⟨z',hzX',.inr ⟨0,rfl⟩⟩,fun x hx hxu => hY (zone_unique s (hYX x hx) hzX' hxu
        (.inr ⟨0,rfl⟩) ▸ hx),fun ht => tip_center s hzX' (hTX _ ht) rfl⟩)
  simp only [atSites,doubles,labels_cons,labels_nil,mul_one,price_nil,price_cons] at hs
  rw [show T.length + Y.length = m-1 by omega,mul_assoc,← sq,rate_sq hν,← mul_assoc] at hs
  refine le_trans (le_of_eq ?_) hs
  rw [Weak.source,label_remove hT]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div,ofMul_pow]
  abel

theorem shift_shift (hz : z ∈ X) (hz' : z' ∈ X) : Dipole.corr ν (Weak.source X Y (tip r 0 z') (tip r 0 z)) ≤
    C * (72 * amplitude ν (r/4))^m * axial ν r := by
  have hXX (x) (hx : x ∈ X) : x ∈ X++Y := List.mem_append_left Y hx
  have hYX (x) (hx : x ∈ Y) : x ∈ X++Y := List.mem_append_right X hx
  have hY (x) (hx : x ∈ X) : x ∉ Y := fun hy => (List.nodup_append.mp s.nodup).2.2 _ hx _ hy rfl
  have hs := word_level s h hz (T := X) (S := Y) (P := []) (N := [tip r 0 z',tip r 0 z]) hm.le (by simp)
    (by simp; omega) hXX hYX s.nodup (by simp) (fun u hu => by
      have hex : ∃ x ∈ X, u = tip r 0 x := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        exact hu.elim (fun h' => ⟨z',hz',h'⟩) fun h' => ⟨z,hz,h'⟩
      obtain ⟨x,hx,rfl⟩ := hex
      exact ⟨⟨x,hXX x hx,.inr ⟨0,rfl⟩⟩,fun y hy hyu => hY x hx (zone_unique s (hYX y hy) (hXX x hx) hyu
        (.inr ⟨0,rfl⟩) ▸ hy),fun ht => tip_center s (hXX x hx) (hXX _ ht) rfl⟩)
  simp only [atSites,doubles,labels_cons,labels_nil,mul_one,price_nil,price_cons] at hs
  rw [hm,← sq,rate_sq hν,← mul_assoc] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
