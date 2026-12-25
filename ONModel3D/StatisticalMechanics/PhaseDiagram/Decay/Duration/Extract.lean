module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot

/-! The outer labels are taken out of the second table one by one, summable/duration.md.
The exchange with the vacuum pairs an outer label with one inner leg, reconnect/exchange.md (1),
and costs the square of the number of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K : Type} [DecidableEq K] {f : K → Window} {W : Window} {C : ℝ}

theorem extract_one (hpos : Positive i j ν) (hx : RootExchange i j ν) (hf : ∀ a, 0 ≤ f a)
    (hW : 0 ≤ W) (S : Finset K) (M : Multiset Window) (hM : ∀ v ∈ M, 0 ≤ v)
    (hc : S.card = M.card + 1) :
    ∃ b ∈ S, windowed i j ν (S.val.map f) (W ::ₘ M) ≤
      (S.card : ℝ) ^ 2 * (two i j ν (f b) W * windowed i j ν ((S.erase b).val.map f) M) := by
  classical
  let L := S ⊕ Option M.ToType
  let w : L → Window := Sum.elim (fun b : S => f b.1) (fun o => o.elim W fun m => m.1)
  let s : L → Bool := Sum.elim (fun _ => true) fun _ => false
  let A : Finset L := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hAc : Aᶜ = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rcases x with x | x <;> simp [A]
  have hw : ∀ x, 0 ≤ w x := by
    rintro (b | (_ | m))
    · exact hf _
    · exact hW
    · exact hM _ (Multiset.coe_mem)
  have hcard : A.card = Aᶜ.card := by
    rw [hAc]
    simp [A, hc, add_comm]
  have hopt : (Finset.univ : Finset (Option M.ToType)).val.map (fun o => o.elim W fun m => m.1) =
      W ::ₘ M := by
    rw [univ_option]
    change Multiset.map _ (none ::ₘ Multiset.map some (Finset.univ : Finset M.ToType).val) = _
    simp only [Multiset.map_cons, Option.elim_none, Multiset.map_map, Function.comp_def,
      Option.elim_some, Multiset.cons_inj_right]
    exact Multiset.map_univ_coe M
  have hattach : (Finset.univ : Finset S).val.map (fun b : S => f b.1) = S.val.map f := by
    rw [Finset.univ_eq_attach, Finset.attach_val]
    exact Multiset.attach_map_val' _ f
  have key := hx L w s 0 0 A hw (by simp) (by simp) hcard (Sum.inr none) (by simp [A])
  simp only [choice, zero_add] at key
  have h1 : (A.filter fun x => s x = true) = ∅ := by
    ext x; rcases x with x | x <;> simp [A, s]
  have h2 : (Aᶜ.filter fun x => s x = false) = ∅ := by
    rw [hAc]; ext x; rcases x with x | x <;> simp [s]
  have h3 : (Aᶜ.filter fun x => s x = true) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    rw [hAc]; ext x; rcases x with x | x <;> simp [s]
  have h4 : (Aᶜᶜ.filter fun x => s x = false) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    rw [compl_compl]; ext x; rcases x with x | x <;> simp [A, s]
  rw [h1, h2, h3, h4] at key
  simp only [Finset.empty_val, Multiset.map_zero, windowed_zero, one_mul, Finset.map_val,
    Multiset.map_map, Function.comp_def, Function.Embedding.coeFn_mk] at key
  rw [show (fun b : S => w (Sum.inl b)) = fun b : S => f b.1 from rfl, hattach,
    show (fun o : Option M.ToType => w (Sum.inr o)) = fun o => o.elim W fun m => m.1 from rfl,
    hopt] at key
  conv_rhs at key => rw [hAc, Finset.sum_map]
  have hterm (b : S) :
      windowed i j ν
          (((insert (Sum.inl b) (A.erase (Sum.inr none))).filter fun x => s x = true).val.map w)
          (((insert (Sum.inl b) (A.erase (Sum.inr none)))ᶜ.filter fun x => s x = false).val.map w) *
        windowed i j ν
          (((insert (Sum.inr none) (Aᶜ.erase (Sum.inl b))).filter fun x => s x = true).val.map w)
          (((insert (Sum.inr none) (Aᶜ.erase (Sum.inl b)))ᶜ.filter fun x => s x = false).val.map w) =
      two i j ν (f b) W * windowed i j ν ((S.erase b).val.map f) M := by
    have e1 : ((insert (Sum.inl b) (A.erase (Sum.inr none))).filter fun x => s x = true) =
        {Sum.inl b} := by
      ext x; rcases x with x | x <;> simp [A, s]
    have e2 : ((insert (Sum.inl b) (A.erase (Sum.inr none)))ᶜ.filter fun x => s x = false) =
        {Sum.inr none} := by
      ext x; rcases x with x | x <;> simp [A, s]
    have e3 : ((insert (Sum.inr none) (Aᶜ.erase (Sum.inl b))).filter fun x => s x = true) =
        (Finset.univ.erase b).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      rw [hAc]; ext x; rcases x with x | x <;> simp [s]
    have e4 : ((insert (Sum.inr none) (Aᶜ.erase (Sum.inl b)))ᶜ.filter fun x => s x = false) =
        (Finset.univ.map ⟨some, Option.some_injective _⟩).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      rw [hAc]; ext x; rcases x with x | (_ | x) <;> simp [s]
      exact fun h => Option.some_ne_none _ (Sum.inr_injective h)
    have e5 : (Finset.univ.erase b).val.map (fun x : S => f x.1) = (S.erase b.1).val.map f := by
      rw [Finset.erase_val, Finset.erase_val, Multiset.map_erase_of_mem _ _ (Finset.mem_univ b),
        hattach, Multiset.map_erase_of_mem _ _ b.2]
    rw [e1, e2, e3, e4]
    simp only [Finset.singleton_val, Multiset.map_singleton, Finset.map_val, Multiset.map_map,
      Function.comp_def, Function.Embedding.coeFn_mk]
    rw [show (fun x : S => w (Sum.inl x)) = fun x : S => f x.1 from rfl, e5]
    refine congrArg₂ (· * ·) rfl (congrArg _ ?_)
    exact Multiset.map_univ_coe M
  simp only [← hAc, Function.Embedding.coeFn_mk, hterm] at key
  have hne : (Finset.univ : Finset S).Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (hc ▸ Nat.succ_pos _ : 0 < S.card)
    exact ⟨⟨b, hb⟩, Finset.mem_univ _⟩
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun b : S => two i j ν (f b) W * windowed i j ν ((S.erase b).val.map f) M) hne
  refine ⟨b, b.2, ?_⟩
  set F := two i j ν (f b) W * windowed i j ν ((S.erase b).val.map f) M
  have hF : 0 ≤ F := by
    refine mul_nonneg (hpos _ _ ?_ ?_) (hpos _ _ ?_ hM)
    · simpa using hf b
    · simpa using hW
    · intro v hv
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hv
      exact hf a
  have hs : √(windowed i j ν (S.val.map f) (W ::ₘ M)) ≤ S.card * √F := by
    refine key.trans ((Finset.sum_le_card_nsmul _ _ (√F) fun a ha =>
      Real.sqrt_le_sqrt (hmax a ha)).trans_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  have hn : 0 ≤ windowed i j ν (S.val.map f) (W ::ₘ M) := by
    refine hpos _ _ (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hv
      exact hf a
    · rcases Multiset.mem_cons.mp hv with rfl | hv
      · exact hW
      · exact hM v hv
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rwa [Real.sq_sqrt hn, mul_pow, Real.sq_sqrt hF] at this

theorem extract (hpos : Positive i j ν) (hx : RootExchange i j ν) (hf : ∀ a, 0 ≤ f a)
    (hW : 0 ≤ W) (hC : 0 ≤ C) (h : ℕ) (S : Finset K) (hS : ∀ b ∈ S, two i j ν (f b) W ≤ C)
    (M : Multiset Window) (hM : ∀ v ∈ M, 0 ≤ v) (hc : S.card = M.card + h) :
    ∃ T ⊆ S, T.card = M.card ∧ windowed i j ν (S.val.map f) (Multiset.replicate h W + M) ≤
      ((S.card : ℝ) ^ 2 * C) ^ h * windowed i j ν (T.val.map f) M := by
  have hpT (T : Finset K) : 0 ≤ windowed i j ν (T.val.map f) M := by
    refine hpos _ _ (fun v hv => ?_) hM
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hv
    exact hf a
  induction h generalizing S with
  | zero => exact ⟨S, subset_rfl, by simpa using hc, by simp⟩
  | succ h ih =>
    have hMW : ∀ v ∈ Multiset.replicate h W + M, 0 ≤ v := by
      intro v hv
      rcases Multiset.mem_add.mp hv with hv | hv
      · exact (Multiset.eq_of_mem_replicate hv) ▸ hW
      · exact hM v hv
    obtain ⟨b, hb, h1⟩ := extract_one hpos hx hf hW S (Multiset.replicate h W + M) hMW
      (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
    obtain ⟨T, hT, hTc, h2⟩ := ih (S.erase b)
      (fun a ha => hS a (Finset.mem_of_mem_erase ha)) (by rw [Finset.card_erase_of_mem hb]; omega)
    refine ⟨T, hT.trans (Finset.erase_subset _ _), hTc, ?_⟩
    rw [Multiset.replicate_succ, Multiset.cons_add]
    have hle : ((S.erase b).card : ℝ) ^ 2 * C ≤ (S.card : ℝ) ^ 2 * C := by
      gcongr
      exact Finset.erase_subset _ _
    have h3 : windowed i j ν ((S.erase b).val.map f) (Multiset.replicate h W + M) ≤
        ((S.card : ℝ) ^ 2 * C) ^ h * windowed i j ν (T.val.map f) M :=
      h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle _) (hpT T))
    calc
      _ ≤ _ := h1
      _ ≤ (S.card : ℝ) ^ 2 * (C * (((S.card : ℝ) ^ 2 * C) ^ h *
          windowed i j ν (T.val.map f) M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hS b hb) h3 (hpos _ _ (fun v hv => ?_) hMW) hC)
          (by positivity)
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hv
        exact hf a
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
