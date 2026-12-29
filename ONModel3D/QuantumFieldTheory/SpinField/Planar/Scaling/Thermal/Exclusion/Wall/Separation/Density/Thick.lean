module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tangent

/-! A bounded observation in a finite slab between two positive
insertions. An additional bounded reading moves with the upper point.
All four reflection costs are paid by the two insertions themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open scoped Topology
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState shift)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : ι → Observable} {C : ℝ} {i k : Fin 3} {a b : ι → ℤ} {q : ℕ}

variable {d e : ι → ℤ} {A W : ι → Observable}

/-- The observation will occupy the closed slab from b to d. -/
structure Gaps (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3)
    (a b d e : ℤ) (n : ℕ) (C : ℝ) (X Y : Observable) : Prop where
  left : a + (ratioCost * (2*n) : ℕ) ≤ b
  right : d + (ratioCost * (2*n) : ℕ) ≤ e
  order : b ≤ d
  hx : Local (lower i a) X
  hy : Local (upper i e) Y
  posX : ∀ σ, 0 ≤ X σ
  posY : ∀ σ, 0 ≤ Y σ
  xa : pair ν i a X X ≤ C
  xd : pair ν i d X X ≤ C
  yb : pair ν i b Y Y ≤ C
  ye : pair ν i e Y Y ≤ C

def Panel (i : Fin 3) (b d : ℤ) (A : Observable) : Prop :=
  Local (upper i b ∩ lower i d) A ∧ ∀ σ, |A σ| ≤ 1

theorem local_mul {S : Set Site} {P Q : Observable} (hp : Local S P) (hq : Local S Q) :
    Local S (P*Q) := by
  obtain ⟨hP,U,hU,hu,hp⟩ := hp
  obtain ⟨hQ,V,hV,hv,hq⟩ := hq
  refine ⟨hP.mul hQ,U ∪ V,hU.union hV,Set.union_subset hu hv,?_⟩
  exact fun _ _ he => congrArg₂ (· * ·)
    (hp (fun x hx => he x (.inl hx))) (hq (fun x hx => he x (.inr hx)))

theorem pair_dom {P Q : Observable}
    (hp : IsBoundedObservable P) (hq : IsBoundedObservable Q)
    (h : ∀ σ, |P σ| ≤ Q σ) (i : Fin 3) (c : ℤ) :
    pair ν i c P P ≤ pair ν i c Q Q := by
  apply integral_mono ((hp.mul (bounded_flip hp i c)).integrable ν)
    ((hq.mul (bounded_flip hq i c)).integrable ν)
  intro σ
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (h σ) (h _) (abs_nonneg _) ((abs_nonneg _).trans (h σ))

theorem plate_zero (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hn : Tendsto n l atTop) (hC : 0 < C)
    (hg : ∀ᶠ j in l, Gaps ν i (a j) (b j) (d j) (e j) (n j) C (X j) (Y j))
    (hp : ∀ᶠ j in l, Panel i (b j) (d j) (A j))
    (hw : ∀ᶠ j in l, Local (upper i (e j)) (W j) ∧ ∀ σ, |W j σ| ≤ 1)
    (h : ∀ s t, Far l n q s → Far l n q t →
      Tendsto (fun j => raw ν (push k (s j) (X j))
        (A j * push k (t j) (Y j * W j))) l (𝓝 0)) :
    Tendsto (fun j => raw ν (X j) (A j * (Y j * W j))) l (𝓝 0) := by
  have hl (t : ι → ℕ) (ht : Far l n q t) :
      Tendsto (fun j => raw ν (X j * A j) (push k (t j) (Y j * W j))) l (𝓝 0) := by
    have hb : ∀ᶠ j in l, Local (upper i (b j)) (A j * push k (t j) (Y j * W j)) ∧
        pair ν i (b j) (A j * push k (t j) (Y j * W j))
          (A j * push k (t j) (Y j * W j)) ≤ C := by
      filter_upwards [hg,hp,hw] with j hj ha hw'
      have he : b j ≤ e j := hj.order.trans
        ((le_add_of_nonneg_right (Int.natCast_nonneg _)).trans hj.right)
      have hact : Local (upper i (b j)) (A j * push k (t j) (Y j * W j)) := by
        refine local_mul (ha.1.mono Set.inter_subset_left) ?_
        exact ((local_mul hj.hy hw'.1).move (tangential hik (t j))).mono
          (fun _ hx => he.trans hx)
      refine ⟨hact,(pair_dom hact.1 (bounded_shift hj.hy.1 _) ?_ i (b j)).trans
        ((pair_shift hr hj.hy.1 hj.hy.1 (b j) (tangential hik (t j))).le.trans hj.yb)⟩
      intro σ
      let τ := QFTInfra.LatticeMaximalCorrelation.translate (Pi.single k (t j : ℤ)) σ
      change |A j σ * (Y j τ * W j τ)| ≤ Y j τ
      rw [abs_mul,abs_mul,abs_of_nonneg (hj.posY τ)]
      exact (mul_le_of_le_one_left (mul_nonneg (hj.posY τ) (abs_nonneg _)) (ha.2 σ)).trans
        (mul_le_of_le_one_right (hj.posY τ) (hw'.2 τ))
    have h₁ := lower_zero hr hik hn hC (a := a) (X := X)
      (hg.mono fun _ hj => ⟨hj.hx,hj.xa⟩) hb (hg.mono fun _ hj => hj.left)
      (fun s hs => h s t hs ht)
    exact h₁.congr (fun j => by simp only [raw,Pi.mul_apply,mul_assoc])
  refine upper_zero (X := fun j => X j * A j) (Y := fun j => Y j * W j)
    (a := d) (b := e) hr hik hn hC ?_ ?_ (hg.mono fun _ hj => hj.right) hl
    |>.congr (fun j => by simp only [raw,Pi.mul_apply,mul_assoc])
  · filter_upwards [hg,hp] with j hj ha
    have he : a j ≤ d j := (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans
      (hj.left.trans hj.order)
    have hact : Local (lower i (d j)) (X j * A j) :=
      local_mul (hj.hx.mono fun _ hx => le_trans hx he) (ha.1.mono Set.inter_subset_right)
    refine ⟨hact,(pair_dom hact.1 hj.hx.1 ?_ i (d j)).trans hj.xd⟩
    intro σ
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hj.posX σ)]
    exact mul_le_of_le_one_right (hj.posX σ) (ha.2 σ)
  · filter_upwards [hg,hw] with j hj hw'
    have hact := local_mul hj.hy hw'.1
    refine ⟨hact,(pair_dom hact.1 hj.hy.1 ?_ i (e j)).trans hj.ye⟩
    intro σ
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hj.posY σ)]
    exact mul_le_of_le_one_right (hj.posY σ) (hw'.2 σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
