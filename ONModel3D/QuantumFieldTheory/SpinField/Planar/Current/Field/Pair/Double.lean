module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Site

/-! When both sites mark the same two strands, the two choices of
relative sign pay for the product of the weights twice. When they
share only one strand the product is still paid once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {R : Rotor V E} {n : E ⊕ V → ℕ} {P : Stitch (At R n)}

def samePair {Γ : Type} (q u : Overlap.Mark Γ) :=
  ∀ a, ∃ b, q.strand a = u.strand b

variable (t : Fin 2 → V) (f : ListAt P t)

omit [Fintype E] in
theorem width_sum (ht : Function.Injective t) : (∑ x, width t x) = 4 := by
  have hs : (Finset.univ.filter fun x => x ∈ Set.range t) = Finset.univ.image t := by
    ext; simp
  rw [show (∑ x, width t x) = (∑ _ ∈ Finset.univ.filter (fun x => x ∈ Set.range t), 2) by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => ite_cond_congr rfl]
  rw [hs,Finset.sum_const,Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_fin]
  decide

omit [DecidableEq V] in
theorem used_two (ht : Function.Injective t) (b : V → Bool)
    (h : samePair (marks t f 0) (marks t f 1)) :
    Fintype.card (pin b (encode t f)).Used ≤ 2 := by
  let g (s : Bool) := image b (encode t f) (which t 1 s)
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨i,rfl⟩ := image_surjective b (encode t f) c
    obtain ⟨i,s,rfl⟩ := which_all t i
    fin_cases i
    · obtain ⟨u,hu⟩ := h s
      refine ⟨u,Subtype.ext ?_⟩
      exact ((seen_eq t f ht 1 u).trans hu.symm).trans (seen_eq t f ht 0 s).symm
    exact ⟨s,rfl⟩
  exact (Fintype.card_le_of_surjective _ hg).trans_eq Fintype.card_bool

omit [DecidableEq V] in
theorem opposite_valid (ht : Function.Injective t) :
    Nonempty (pin (signs t) (encode t f)).Solution :=
  ordered_solution _ _ (alt_ordered t f ht (by
    intro i j hij he
    omega))

def pairPrice (R : Rotor V E) (n : E ⊕ V → ℕ) (t : Fin 2 → V) :=
  ∏ i, cost (R := R) (n := n) (t i)

theorem price_pos (R : Rotor V E) (n : E ⊕ V → ℕ) :
    0 < pairPrice R n t := Finset.prod_pos fun _ _ => cost_pos _

theorem extra (ht : Function.Injective t) (b : V → Bool) :
    pairPrice R n t + (if samePair (marks t f 0) (marks t f 1) then pairPrice R n t else 0) ≤
      (reward (signs t) (encode t f) + reward b (encode t f)) / 2 := by
  let e := encode t f
  obtain ⟨a⟩ := opposite_valid t f ht
  have he := observed_eq t ht (signs t) e a
  rw [width_sum _ ht] at he
  let r := Fintype.card (pin (signs t) e).Used
  have hx (u : ℕ) (hu : r ≤ u) :
      pairPrice R n t * 2^4 ≤ reward (signs t) e * 2^u :=
    he.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hu)
      (reward_nonneg _ _))
  have hn := reward_nonneg b e
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  by_cases hg : samePair (marks t f 0) (marks t f 1)
  · rw [ite_eq_left hg]
    linarith only [hx 2 (used_two _ _ ht _ hg),hn]
  rw [ite_eq_right hg,add_zero]
  by_cases hs : r ≤ 3
  · linarith only [hx 3 hs,hn]
  have hi : Function.Injective (seen e) := by
    have hj : Function.Injective (image (signs t) e) := by
      by_contra h
      have hk := Fintype.card_lt_of_surjective_not_injective _ (image_surjective (signs t) e) h
      rw [Fintype.card_sigma] at hk
      simp only [Fintype.card_fin,width_sum _ ht] at hk
      exact hs (Nat.le_of_lt_succ hk)
    exact fun _ _ h => hj (Subtype.ext h)
  have hd : distinct e := ⟨fun u => by
    obtain ⟨i,s,rfl⟩ := which_all t u
    rw [show e = encode t f from rfl,seen_eq _ _ ht]
    exact marked_open t f i s,hi⟩
  have hq (c : V → Bool) : reward c e = pairPrice R n t := by
    obtain ⟨g⟩ := ordered_solution _ _ (distinct_ordered e hd c)
    have hh := observed_eq t ht c e g
    rw [used_exact e hd c] at hh
    exact mul_right_cancel₀ (by positivity : (2:ℝ) ^ (∑ x, width t x) ≠ 0) hh
  rw [hq,hq]
  ring_nf
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end

/-! Repeated contacts of a pair of open strands. The same ordered
pairing may be read in either order at the second site. The entire
extra term lies below the two opposite-sign physical readings. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open MeasureTheory StatisticalMechanics PhaseDiagram XY XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {R : Rotor V E} {n : E ⊕ V → ℕ} (P : Stitch (At R n)) (t : Fin 2 → V)

theorem site_cost (x : V) :
    site P x = Fintype.card (SlotAt P x) * cost (R := R) (n := n) x :=
  atSite_sum P x

theorem site_pair :
    site P (t 0) * site P (t 1) = ∑ _ : ListAt P t, pairPrice R n t := by
  rw [site_cost,site_cost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_pi,Fin.prod_univ_two,pairPrice,Fin.prod_univ_two,Nat.cast_mul]
  ring

def doubled :=
  ∑ f : ListAt P t,
    if samePair (marks t f 0) (marks t f 1) then pairPrice R n t else 0

theorem doubled_nonneg : 0 ≤ doubled P t :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (price_pos t R n).le le_rfl

theorem doubled_le : doubled P t ≤ site P (t 0) * site P (t 1) := by
  rw [site_pair]
  refine Finset.sum_le_sum fun _ _ => ?_
  split
  · exact le_rfl
  exact (price_pos t R n).le

theorem paired_le (ht : Function.Injective t) :
    site P (t 0) * site P (t 1) + doubled P t ≤
      (ratio (width t) (signs t) P + ratio (width t) (fun _ => true) P) / 2 := by
  let S := Finset.univ.image (encode (P := P) t)
  have hs (b : V → Bool) :
      ∑ f : ListAt P t, reward b (encode t f) ≤ ratio (width t) b P := by
    rw [ratio_sum,← Finset.sum_image (encode_inj t ht).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => reward_nonneg _ _)
  rw [site_pair,doubled,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun f _ => extra t f ht (fun _ => true)).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add (hs _) (hs _)) zero_le_two

omit [Fintype V] in
theorem two_sites (ht : Function.Injective t) (u : V) :
    source (width t u) (signs t u) = 2 * (second (t 0) - second (t 1)) u ∧
    source (width t u) true = 2 * (second (t 0) + second (t 1)) u := by
  have hn : t 0 ≠ t 1 := ht.ne (by decide)
  by_cases hu : u ∈ Set.range t
  · obtain ⟨i,rfl⟩ := hu
    rw [signs_at _ ht,two]
    fin_cases i <;> simp [source,parity,second,hn,Ne.symm hn]
  have h₀ : u ≠ t 0 := fun h => hu ⟨0,h.symm⟩
  have h₁ : u ≠ t 1 := fun h => hu ⟨1,h.symm⟩
  simp [source,width,hu,second,h₀,h₁]

theorem read_square (R : Rotor V E) (A : V → ℤ) (b : V → Bool)
    (he : ∀ u, source (width t u) (b u) = 2 * A u) :
    Integrable (fun ω : Draw R => ratio (width t) b ω.2.2) (law R) ∧
    (∫ ω : Draw R, ratio (width t) b ω.2.2 ∂law R) = R.read (integerCharge A) ^ 2 := by
  have hk : A + -A = fun _ => source 0 true := by funext x; simp [source]
  have hl : A - -A = fun u => source (width t u) (b u) := by
    funext u
    rw [Pi.sub_apply,Pi.neg_apply,he]
    ring
  simpa only [ratio_zero,one_mul,integerCharge_neg,Rotor.read,XY.Current.fourier_inv,sq]
    using paired_integral R A (-A) 0 (width t) (fun _ => true) b hk hl

def repeated (R : Rotor V E) := ∫ ω : Draw R, doubled ω.2.2 t ∂law R

theorem repeated_integrable (R : Rotor V E) :
    Integrable (fun ω : Draw R => doubled ω.2.2 t) (law R) := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (doubled_nonneg ω.2.2 t)]
  exact (doubled_le ω.2.2 t).trans ((mul_le_of_le_one_right
    ((pattern ω.2.2).site_nonneg _) ((pattern ω.2.2).site_le _)).trans
      ((pattern ω.2.2).site_le _))

theorem repeated_bound (R : Rotor V E) :
    repeated t R ≤ (overlap R).pair (t 0) (t 1) :=
  integral_mono (repeated_integrable t R) ((overlap R).integrable_pair _ _)
    (fun ω => doubled_le ω.2.2 t)

theorem square_bound (R : Rotor V E) (ht : Function.Injective t) :
    (overlap R).pair (t 0) (t 1) + repeated t R ≤
      (H R (t 0) (t 1) ^ 2 + N R (t 0) (t 1) ^ 2) / 2 := by
  obtain ⟨h₁,e₁⟩ := read_square t R _ _ (fun u => (two_sites t ht u).1)
  obtain ⟨h₂,e₂⟩ := read_square t R _ (fun _ => true) (fun u => (two_sites t ht u).2)
  rw [integerCharge_sub,character_second,character_second] at e₁
  rw [character_add,character_second,character_second] at e₂
  have hi : Integrable (fun ω : Draw R =>
      site ω.2.2 (t 0) * site ω.2.2 (t 1)) (law R) := (overlap R).integrable_pair _ _
  have hj := repeated_integrable t R
  have h := integral_mono (hi.add hj) ((h₁.add h₂).div_const (2:ℝ))
    (fun ω => paired_le ω.2.2 t ht)
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,integral_div,integral_add h₁ h₂,e₁,e₂] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
