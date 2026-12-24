module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Stationary

/-! The box kernel is jointly continuous in the field and in all coordinates.
Parameters of the sources are added to the graph as further sites without
bonds. The kernel of the infinite volume is a measurable function of the
amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function
open FixedCenter.Large.Wick
open Mark (mass mass_pos pin)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped Topology

section Parameter

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {J : V → V → ℝ}

/-- Open paths depend continuously on parameters of the sources. -/
theorem continuous_path_parameter {g : (W → ℝ) → V → (V → ℝ) → ℝ}
    (hg : ∀ i, Continuous fun p : (W → ℝ) × (V → ℝ) => g p.1 i p.2) (i : V) :
    Continuous fun p : (W → ℝ) × (V → ℝ) => path J (g p.1) i p.2 := by
  let K : V ⊕ W → V ⊕ W → ℝ := fun x y => Sum.elim (fun i => Sum.elim (J i) (fun _ => 0) y)
    (fun _ => 0) x
  let G : V ⊕ W → (V ⊕ W → ℝ) → ℝ :=
    Sum.elim (fun i R => g (R ∘ Sum.inr) i (R ∘ Sum.inl)) fun _ _ => 0
  have hG (x : V ⊕ W) : Continuous (G x) := by
    rcases x with i | w
    · exact (hg i).comp (f := fun R : V ⊕ W → ℝ => (R ∘ Sum.inr, R ∘ Sum.inl))
        ((continuous_pi fun w => continuous_apply (Sum.inr w)).prodMk
          (continuous_pi fun i => continuous_apply (Sum.inl i)))
    · exact continuous_const
  have h (q : W → ℝ) (i : V) : (fun r => path K G (.inl i) (Sum.elim r q)) = path J (g q) i := by
    have hc : Continuous fun r : V → ℝ => (Sum.elim r q : V ⊕ W → ℝ) :=
      continuous_pi fun x => by
        rcases x with i | w
        · exact continuous_apply i
        · exact continuous_const
    refine path_unique (J := J) (g := g q) (f := fun i r => path K G (.inl i) (Sum.elim r q))
      (fun i => (hg i).comp (continuous_const.prodMk continuous_id))
      (fun i => (continuous_path hG _).comp hc) (fun i => ?_) i
    funext r
    have h1 := congrFun (path_eq (J := K) hG (.inl i)) (Sum.elim r q)
    refine h1.trans ?_
    simp only [sweep, Sum.elim_inl, Sum.update_elim_inl, Fintype.sum_sum_type]
    refine congrArg (r i * ·) (intervalIntegral.integral_congr fun t _ => ?_)
    have h2 : ∑ w : W, K (.inl i) (.inr w) * path K G (.inr w) (Sum.elim (update r i t) q) = 0 :=
      Finset.sum_eq_zero fun w _ => zero_mul _
    simp only [h2, add_zero]
    rfl
  refine ((continuous_path hG (.inl i)).comp (f := fun p : (W → ℝ) × (V → ℝ) =>
    (Sum.elim p.2 p.1 : V ⊕ W → ℝ)) (continuous_pi fun x => ?_)).congr fun p => congrFun (h p.1 i) p.2
  rcases x with i | w
  · exact (continuous_apply i).comp continuous_snd
  · exact (continuous_apply w).comp continuous_fst

theorem continuous_mass_joint (J : V → V → ℝ) :
    Continuous fun p : (V → ℝ) × (V → ℝ) => mass J p.1 p.2 := by
  unfold mass Mark.signSum energy signed
  fun_prop

/-- The marked kernel is continuous in the field and the amplitudes. -/
theorem continuous_kernel_joint (J : V → V → ℝ) (i j : V) :
    Continuous fun p : (V → ℝ) × (V → ℝ) => Mark.kernel J p.1 p.2 i j := by
  simp only [Mark.kernel_eq_path]
  refine (continuous_path_parameter (J := J) (g := fun ℓ => pin (mass J ℓ) j) (fun k => ?_) i).div
    (continuous_mass_joint J) fun p => (mass_pos p.2).ne'
  unfold pin
  split_ifs
  exacts [continuous_mass_joint J, continuous_const]

end Parameter

variable {β s : ℝ} {Λ : Finset Site} {x y : Site}

theorem continuous_boxKernel (β : ℝ) (Λ : Finset Site) (x y : Site) :
    Continuous fun p : ℝ × (Site → ℝ) => boxKernel β p.1 Λ p.2 x y := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · simp only [boxKernel_in β _ _ h.1 h.2]
    refine (continuous_kernel_joint (inner β Λ) _ _).comp
      (f := fun p : ℝ × (Site → ℝ) => (outer β p.1 Λ p.2, within Λ p.2)) (Continuous.prodMk ?_ ?_)
    · refine continuous_pi fun i => continuous_fst.add (continuous_finsetSum _ fun z _ => ?_)
      exact continuous_const.mul ((continuous_apply z).comp continuous_snd)
    · exact continuous_pi fun i => (continuous_apply i.val).comp continuous_snd
  · simp only [boxKernel_out β _ _ h]
    exact continuous_const

/-- The kernel is a measurable function of nonnegative random amplitudes. -/
theorem measurable_kernel {X : Type*} [MeasurableSpace X] {a : X → Site → ℝ} (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (ha : ∀ ω x, 0 ≤ a ω x) (hm : Measurable a) (x y : Site) :
    Measurable fun ω => kernel β s (a ω) x y :=
  measurable_of_tendsto_metrizable (f := fun n ω => boxKernel β s (box n) (a ω) x y)
    (fun n => ((continuous_boxKernel β (box n) x y).measurable).comp (measurable_const.prodMk hm))
    (tendsto_pi_nhds.mpr fun ω => (tendsto_boxKernel hβ hs (ha ω) x y).comp tendsto_box)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
