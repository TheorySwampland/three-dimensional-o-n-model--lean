module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Stay

/-! Cut a stay at the least remaining radius that still satisfies
the magnetic clock bound. Below that radius the extra continuation
is zero. The whole remaining integral there is paid at the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (a : I) {r : I → ℝ} {d : (I → ℝ) → ℝ} {ε : ℝ}

omit [Fintype I] in
private theorem order {s t : ℝ} (h : s ≤ t) :
    Function.update r a s ≤ Function.update r a t := by
  intro i
  by_cases he : i = a
  · rwa [he,Function.update_self,Function.update_self]
  rw [Function.update_of_ne he,Function.update_of_ne he]

omit [Fintype I] in
theorem update_nonneg (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Function.update r a t := record_nonneg (a := a) (h := initial r) hr ht

omit [Fintype I] in
theorem update_le {t : ℝ} (ht : t ≤ r a) :
    Function.update r a t ≤ r := record_le (a := a) (h := initial r) ht

omit [Fintype I] in
theorem point (hr : 0 ≤ r) (hd : Continuous d) (he : d r ≤ ε) :
    ∃ x ∈ Set.Icc 0 (r a), d (Function.update r a x) ≤ ε ∧
      ∀ t ∈ Set.Ioo 0 x, ε < d (Function.update r a t) := by
  have hc : IsClosed {t | d (Function.update r a t) ≤ ε} :=
    isClosed_le (hd.comp (update_cts a r)) continuous_const
  have h := (show IsCompact (Set.Icc (0:ℝ) (r a)) from isCompact_Icc).inter_right hc
  have hmem : d (Function.update r a (r a)) ≤ ε := by simpa using he
  obtain ⟨x,⟨hx,hx'⟩,hl⟩ := h.exists_isLeast ⟨r a,⟨hr a,le_rfl⟩,hmem⟩
  exact ⟨x,hx,hx',fun t ht => lt_of_not_ge fun ht' =>
    ht.2.not_ge (hl (show t ∈ _ from ⟨⟨ht.1.le,ht.2.le.trans hx.2⟩,ht'⟩))⟩

private theorem cut (F : (I → ℝ) → ℝ≥0∞) {x : ℝ} (hx : x ≤ r a) :
    stay G a r F =
      stay G a (Function.update r a x) F +
        ∫⁻ t in Set.Ioo 0 (r a) ∩ Set.Ici x,
          F (Function.update r a t) * Z G (Function.update r a t) := by
  have hs : Set.Ioo 0 (r a) = Set.Ioo 0 x ∪ (Set.Ioo 0 (r a) ∩ Set.Ici x) := by
    ext t
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici]
    rcases lt_or_ge t x with h|h
    · exact ⟨fun h' => .inl ⟨h'.1,h⟩,fun h' =>
        ⟨h'.elim And.left (fun hu => hu.1.1),h.trans_le hx⟩⟩
    · simp [h.not_gt,h]
  have hd : Disjoint (Set.Ioo 0 x) (Set.Ioo 0 (r a) ∩ Set.Ici x) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.not_ge h'.2
  simp only [stay,Function.update_self,Function.update_idem]
  conv_lhs => rw [hs]
  rw [lintegral_union (measurableSet_Ioo.inter measurableSet_Ici) hd]

theorem extend (hr : 0 ≤ r) (hd : Continuous d) (hm : Antitone d) (he : d r ≤ ε)
    {F H W : (I → ℝ) → ℝ≥0∞} (hf : Measurable F)
    (hb : ∀ s, 0 ≤ s → s ≤ r → d s ≤ ε → stay G a s F ≤ stay G a s W)
    (hz : ∀ s, ε < d s → H s = 0)
    (hu : ∀ s, 0 ≤ s → s ≤ r → d s ≤ ε → 0 < s a → F s + H s ≤ W s) :
    stay G a r F + stay G a r H ≤ stay G a r W := by
  obtain ⟨x,hx,hx',hl⟩ := point a hr hd he
  rw [← stay_add G a r hf,cut G a _ hx.2,cut G a W hx.2]
  refine add_le_add (le_trans ?_ (hb _ (update_nonneg a hr hx.1) (update_le a hx.2) hx')) ?_
  · simp only [stay,Function.update_self,Function.update_idem]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [hz _ (hl t ht),add_zero]
  · refine setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Ici) fun t ht => ?_
    have hg := (hm (order (r := r) a ht.2)).trans hx'
    have hp : 0 < Function.update r a t a := by rw [Function.update_self]; exact ht.1.1
    exact mul_le_mul_left
      (hu _ (update_nonneg a hr ht.1.1.le) (update_le a ht.1.2.le) hg hp) _

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
