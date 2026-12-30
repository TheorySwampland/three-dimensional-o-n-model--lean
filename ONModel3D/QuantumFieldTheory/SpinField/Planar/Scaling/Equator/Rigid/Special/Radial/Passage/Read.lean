module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Weak

/-! The plane jump of vectors with local approximations fixes the weak response to every growing time test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {X : H →L[ℂ] H} {a b s r q : ℝ}

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))

local notation "Φ" => g.heated hR hT

theorem plate_test (hc : Clock (time R) heat) (hd : g.Conserved hR hT)
    (hg : g.Local net) (hreal : g.Real) (ho : g.order = 3)
    (hO : Regions R net Ω A B)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hr : 0 < r) (hq : r ≤ q) (ha : 0 < a) (hb : 0 < b) (u v : H) {x y : H}
    (hclip : Clips A r (heat a u) (heat b v) x y) {z : ℂ}
    (h : Tendsto (fun s => plane q (turn g (heat a u) (heat b v) x y s)) (𝓝[>] 0) (𝓝 z))
    (j : ℕ) :
    ⟪(Φ).field hc (profile q (hr.trans_le hq) j) ⟨heat a u,hc.regular _ ha _⟩,y⟫_ℂ -
    ⟪x,(Φ).field hc (profile q (hr.trans_le hq) j) ⟨heat b v,hc.regular _ hb _⟩⟫_ℂ =
      if j = 0 then z else 0 := by
  let w := turn g (heat a u) (heat b v) x y
  let f := profile q (hr.trans_le hq) j
  obtain ⟨C,hC,hfar⟩ := turn_control g hT hg ho hO hsym hr hq ha hb u v hclip
  obtain ⟨K,_,hk⟩ := profile_bound (hr.trans_le hq) hC j
  have h₁ : Tendsto (fun s => if j = 0 then plane q (w s) else (0:ℂ)) (𝓝[>] 0)
      (𝓝 (if j = 0 then z else 0)) := by
    by_cases hj : j = 0
    · simpa only [ite_eq_left hj] using h
    · simp only [ite_eq_right hj,tendsto_const_nhds]
  have h₂ : Tendsto (fun s => test f (w s) - (if j = 0 then plane q (w s) else 0))
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    have hl := hi.sqrt.const_mul K
    rw [Real.sqrt_zero,mul_zero] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [self_mem_nhdsWithin,hfar] with s hs hf
    exact hk _ (turn_continuous g hR _ _ _ _ s) (turn_gradient g hR hT hd _ _ _ _ hs)
      _ (Real.sqrt_nonneg s) hf
  have hl : Tendsto (fun s => test f (w s)) (𝓝[>] 0)
      (𝓝 (if j = 0 then z else 0)) := by
    simpa only [sub_add_cancel,zero_add] using h₂.add h₁
  refine tendsto_nhds_unique ?_ hl
  have ht := (((Φ).field_tendsto hc f ⟨_,hc.regular _ ha u⟩).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := y))).sub
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) ((Φ).field_tendsto hc f ⟨_,hc.regular _ hb v⟩))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold test w
  rw [turn_smeared g hR hT,heated_real g hR hT hreal f s hs (heat a u) y]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] H) {D : Set E} (Y : H → H)

/-- The jump against a single plane letter on a total set of vectors. -/
def PlaneLaw (D : Set E) (r : ℝ) : Prop :=
  ∀ q ≥ r, ∀ a > 0, ∀ b > 0, ∀ u ∈ D, ∀ v ∈ D,
    Tendsto (fun s => plane q (turn g (heat a (L u)) (heat b (L v))
      (Y (heat a (L u))) (Y (heat b (L v))) s)) (𝓝[>] 0)
      (𝓝 (⟪energy (time R) (heat a (L u)),Y (heat b (L v))⟫_ℂ -
        ⟪Y (heat a (L u)),energy (time R) (heat b (L v))⟫_ℂ))

theorem responds (hc : Clock (time R) heat) (hd : g.Conserved hR hT) (hg : g.Local net)
    (hreal : g.Real) (ho : g.order = 3) (hO : Regions R net Ω A B)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hD : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (hY : ∀ a > 0, ∃ A : E →L[ℂ] H, ∀ u, A u = Y (heat a (L u)))
    (hr : 0 < r) (h : PlaneLaw g L Y D r)
    (hclip : ∀ a > 0, ∀ b > 0, ∀ u ∈ D, ∀ v ∈ D, Clips A r (heat a (L u)) (heat b (L v))
      (Y (heat a (L u))) (Y (heat b (L v)))) {r' : ℝ} (hr' : 0 < r') :
    Responds Φ hc (expanding r' hr') (range L) Y := by
  refine responds_of_dense Φ hc _ L hD hY fun a ha b hb j => ?_
  have hn : ∀ᶠ n : ℕ in atTop, r / r' ≤ 2^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop _
  filter_upwards [hn] with n hn
  have hq : r ≤ (grow r' hr' n).val := (div_le_iff₀ hr').mp hn
  intro u hu v hv
  exact plate_test g hR hT hc hd hg hreal ho hO hsym hr hq ha hb _ _
    (hclip a ha b hb u hu v hv) (h _ hq a ha b hb u hu v hv) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
