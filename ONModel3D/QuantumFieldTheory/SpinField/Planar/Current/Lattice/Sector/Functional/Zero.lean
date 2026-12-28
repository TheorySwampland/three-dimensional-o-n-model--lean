module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Spell

/-!
# The functional vanishes on all spin words

Move the word far in front of the mirror. The overlap identities remove two
spins of different components against the doubled rest. The two distant
halves then factor, and the vacuum mean of the rest does not vanish on a
dense set of configurations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Filter QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound (Base)
open scoped Topology

variable {E D : Word → ℝ} {g q : ℝ} {w : Word} {u v : Point 2}

theorem pair_zero (hE : Mean E) (h : Source E D g q) {x y : Point 2} (hxy : x ≠ y) :
    D (spinAt 0 x + spinAt 1 y) = 0 := by
  rw [leg_eq h hxy]
  exact leg_zero hE h (sub_ne_zero.mpr hxy.symm)

theorem front_ne_mirror {x y : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) : x ≠ mirror y := by
  intro he
  have h₀ := congrFun he 0
  rw [mirror_zero_coord] at h₀
  linarith only [h₀, hx, hy]

theorem separated_double (hw : Front w) (hs : Separated w) : Separated (w + flip w) := by
  refine separated_add.mpr ⟨hs, separated_flip.mpr hs, ?_⟩
  intro a ha b hb
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
  exact front_ne_mirror (hw a ha) (hw c hc)

/-- The doubled word annihilates both ordered products of two spins. -/
theorem overlap_zero (hE : Mean E) (h : Source E D g q) (hw : Magnetic w) (hf : Front w)
    (hu : 0 < u 0) (hv : 0 < v 0) (hs : Separated (spinAt 0 u + spinAt 1 v + w)) :
    D (spinAt 0 u + spinAt 1 v + (w + flip w)) = 0 := by
  have hs' := separated_add.mp hs
  have huv : u ≠ v := (separated_add.mp hs'.1).2.2 (.inl 0, u) (Multiset.mem_singleton_self _)
    (.inl 1, v) (Multiset.mem_singleton_self _)
  have h₁ : u ≠ mirror v := front_ne_mirror hu hv
  have h₂ : mirror u ≠ v := (front_ne_mirror hv hu).symm
  have h₃ : mirror u ≠ mirror v := mirror_injective.ne huv
  have hz₁ : firstFold D u v 0 = 0 := by
    simp only [firstFold, add_zero, pair_zero hE h huv, pair_zero hE h h₁, pair_zero hE h h₂,
      pair_zero hE h h₃, sub_self]
  have hz₂ : secondFold D u v 0 = 0 := by
    simp only [secondFold, add_zero, pair_zero hE h huv, pair_zero hE h h₁, pair_zero hE h h₂,
      pair_zero hE h h₃, sub_self]
  have ho₁ := h.overlap_first u v w hw hf hu hv hs hz₁
  have ho₂ := h.overlap_second u v w hw hf hu hv hs hz₂
  have hall : Front (spinAt 0 u + spinAt 1 v + w) := by
    intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · rcases Multiset.mem_add.mp ha with ha | ha
      · rw [Multiset.mem_singleton.mp ha]; exact hu
      · rw [Multiset.mem_singleton.mp ha]; exact hv
    · exact hf a ha
  have hm : Magnetic (spinAt 0 u + spinAt 1 v + (w + flip w)) :=
    ((magnetic_spinAt _ _).add (magnetic_spinAt _ _)).add (hw.add hw.flip)
  have hsep : Separated (spinAt 0 u + spinAt 1 v + (w + flip w)) := by
    have hd := separated_double hall hs
    refine (Multiset.nodup_of_le (Multiset.map_le_map ?_) hd)
    rw [flip_add_word, ← add_assoc]
    refine add_le_add le_rfl ?_
    exact Multiset.le_add_left _ _
  have hf' := h.flip _ hsep
  rw [hm.sign, neg_one_mul, flip_add_word, flip_add_word, flip_add_word, flip_spinAt, flip_spinAt,
    flip_flip, add_comm (flip w) w] at hf'
  unfold firstFold at ho₁
  unfold secondFold at ho₂
  linarith only [ho₁, ho₂, hf']

/-- The functional vanishes unless the mean of the rest does. -/
theorem mean_or_zero (hE : Mean E) (h : Source E D g q) (hw : Magnetic w)
    (hs : Separated (spinAt 0 u + spinAt 1 v + w)) (hc : ∀ j, Even (color j w)) :
    E w * D (spinAt 0 u + spinAt 1 v + w) = 0 := by
  let P := spinAt 0 u + spinAt 1 v + w
  have hg := h.even_power
  have hP : Magnetic P := ((magnetic_spinAt _ _).add (magnetic_spinAt _ _)).add hw
  have hsw : Separated w := (separated_add.mp hs).2.1
  have hcard : Even (Multiset.card w) := by
    rw [card_color hw]
    exact (hc 0).add (hc 1)
  have hcardP : Even (Multiset.card P) := by
    change Even (Multiset.card (spinAt 0 u + spinAt 1 v + w))
    rw [Multiset.card_add]
    exact Even.add (⟨1, rfl⟩ : Even (Multiset.card (spinAt 0 u + spinAt 1 v))) hcard
  have hodd : Odd (color 0 P) := by
    change Odd (color 0 (spinAt 0 u + spinAt 1 v + w))
    rw [color_add, color_add]
    rw [color_spinAt, color_spinAt]
    exact Odd.add_even (by decide) (hc 0)
  obtain ⟨r, hr, hPr⟩ := exists_extent P
  obtain ⟨C, d₀, hC, hd₀, hb⟩ := h.two P (flip w) hP hw.flip hs (separated_flip.mpr hsw) hcardP
    (by rwa [card_flip])
  have hbound : ∀ᶠ L : ℝ in atTop, |E w * D P| ≤ C * L ^ (2 - 2 * g) := by
    filter_upwards [eventually_ge_atTop d₀, eventually_gt_atTop r, eventually_gt_atTop 0]
      with L h₁ h₂ h₃
    let x : Point 2 := Pi.single 0 L
    have hx₀ : x 0 = L := Pi.single_eq_same _ _
    have hxn : ‖x‖ = L := by
      simp only [x, Pi.norm_single, Real.norm_eq_abs, abs_of_pos h₃]
    have hfront : Front (shift x P) := front_shift hPr (by rw [hx₀]; exact h₂)
    have hshift : shift x P = spinAt 0 (u + x) + spinAt 1 (v + x) + shift x w := by
      simp only [P, shift_add_word, shift_spinAt]
    have hu' : 0 < (u + x) 0 := hfront (.inl 0, u + x) (by
      rw [hshift]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)))))
    have hv' : 0 < (v + x) 0 := hfront (.inl 1, v + x) (by
      rw [hshift]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))))
    have hw' : Front (shift x w) := fun a ha => hfront a (by
      rw [hshift]
      exact Multiset.mem_add.mpr (.inr ha))
    have hsep : Separated (shift x P) := (separated_shift x).mpr hs
    have hzero := overlap_zero hE h (hw.shift x) hw' hu' hv' (hshift ▸ hsep)
    rw [← add_assoc, ← hshift, flip_shift] at hzero
    have hdist : L ≤ dist x (mirror x) := by
      refine le_trans ?_ ((norm_le_pi_norm (x - mirror x) 0).trans_eq (dist_eq_norm _ _).symm)
      rw [Pi.sub_apply, mirror_zero_coord, hx₀, sub_neg_eq_add, Real.norm_eq_abs]
      exact (by linarith only [h₃] : L ≤ L + L).trans (le_abs_self _)
    have hh := hb x (mirror x) L L h₁ hxn.le (by rw [mirror_norm, hxn]) hdist
    rw [hzero, hE.odd P 0 hP hs hodd, zero_mul, sub_zero, zero_sub, abs_neg,
      hE.flip w hw hsw, h.shift P x hs] at hh
    refine hh.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add h₃, ← sub_eq_add_neg]
  have hlim : Tendsto (fun L : ℝ => C * L ^ (2 - 2 * g)) atTop (𝓝 0) := by
    have hn : Tendsto (fun L : ℝ => L ^ (2 - 2 * g)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < 2 * g - 2)
    simpa only [mul_zero] using hn.const_mul C
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hbound) (abs_nonneg _))

/-- The end of the determinant argument: no spin word is seen. -/
theorem vanishes (hE : Mean E) (h : Source E D g q) (hw : Magnetic w) (hs : Separated w) :
    D w = 0 := by
  by_cases hc : ∃ j, Even (color j w)
  · obtain ⟨j, hj⟩ := hc
    exact h.parity w j hw hs hj
  push Not at hc
  have hodd : ∀ j : Fin 2, Odd (color j w) := hc
  have hex (j : Fin 2) : ∃ p : Point 2, ((.inl j, p) : Letter) ∈ w := by
    obtain ⟨a, ha, he⟩ := Multiset.countP_pos.mp (hodd j).pos
    exact ⟨a.2, by rw [← he]; exact ha⟩
  obtain ⟨u, hu⟩ := hex 0
  obtain ⟨v, hv⟩ := hex 1
  obtain ⟨w₁, hw₁⟩ := Multiset.exists_cons_of_mem hu
  have hv₁ : ((.inl 1, v) : Letter) ∈ w₁ := by
    rw [hw₁] at hv
    rcases Multiset.mem_cons.mp hv with he | he
    · exact absurd (Sum.inl.inj (congrArg Prod.fst he)) (by decide)
    · exact he
  obtain ⟨w₂, hw₂⟩ := Multiset.exists_cons_of_mem hv₁
  have he : w = spinAt 0 u + spinAt 1 v + w₂ := by
    rw [hw₁, hw₂, add_assoc]
    rfl
  have hm₂ : Magnetic w₂ := fun a ha => hw a (by
    rw [he]
    exact Multiset.mem_add.mpr (.inr ha))
  have heven (j : Fin 2) : Even (color j w₂) := by
    have ho := hodd j
    rw [he, color_add, color_add] at ho
    have h₀ : color j (spinAt 0 u) + color j (spinAt 1 v) = 1 := by
      rw [color_spinAt, color_spinAt]
      fin_cases j <;> rfl
    rw [h₀, add_comm] at ho
    exact Nat.not_odd_iff_even.mp fun hh => (Nat.not_odd_iff_even.mpr (hh.add_one)) ho
  obtain ⟨n, l, y, hy⟩ := exists_word hm₂
  let F (y : Config 2 n) : Config 2 (n + 2) := Fin.cons u (Fin.cons v y)
  have hword (y : Config 2 n) : word (.inl ∘ (Fin.cons 0 (Fin.cons 1 l) : Fin (n + 2) → Fin 2))
      (F y) = spinAt 0 u + spinAt 1 v + word (.inl ∘ l) y := by
    have hl : (.inl ∘ (Fin.cons 0 (Fin.cons 1 l) : Fin (n + 2) → Fin 2) : Fin (n + 2) → Base) =
        Fin.cons (.inl 0) (Fin.cons (.inl 1) (.inl ∘ l)) := by
      funext k
      refine Fin.cases rfl (fun k => Fin.cases rfl (fun k => rfl) k) k
    rw [hl, word_cons, word_cons, ← add_assoc]
    rfl
  have hFc : Continuous F :=
    continuous_const.finCons (A := fun _ : Fin (n + 2) => Point 2)
      (continuous_const.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_id)
  have hFi : Function.Injective (F y) := by
    rw [← word_separated (.inl ∘ (Fin.cons 0 (Fin.cons 1 l) : Fin (n + 2) → Fin 2)), hword, ← hy,
      ← he]
    exact hs
  have hyi : Function.Injective y :=
    (Fin.cons_injective_iff.mp (Fin.cons_injective_iff.mp hFi).2).2
  have hopen := (Stress.Fixed.Construction.isOpen_injective_config (n + 2)).mem_nhds hFi
  have hcont := ((h.continuous (n + 2) (Fin.cons 0 (Fin.cons 1 l))).continuousAt hopen).comp
    (f := F) hFc.continuousAt
  rw [he, hy, ← hword]
  by_contra hne
  have hnear := (hcont.eventually_ne hne).and (hFc.continuousAt.eventually hopen)
  obtain ⟨x, ⟨hx, hxi⟩, -, hmean⟩ := hE.dense n l
    (fun j => by rw [word_color _ 0 y, ← hy]; exact heven j) y hyi _ hnear
  have hsx : Separated (spinAt 0 u + spinAt 1 v + word (.inl ∘ l) x) := by
    rw [← hword]
    exact (word_separated _ _).mpr hxi
  have hz := mean_or_zero hE h (word_magnetic l x) hsx
    (fun j => by rw [word_color _ x y, ← hy]; exact heven j)
  refine hx ?_
  change D (word _ (F x)) = 0
  rw [hword]
  exact (mul_eq_zero.mp hz).resolve_left hmean

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
