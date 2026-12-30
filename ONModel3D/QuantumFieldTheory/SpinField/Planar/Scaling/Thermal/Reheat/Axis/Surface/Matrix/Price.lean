module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading

/-! Uniform costs for a remote partner and uniform tails for each
separated pair are used on the same refining mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Set Real Filter
open Equator.Loop.Time
open Lower (test_shift window_shift closure_gap_shift)
open Lower.Contact (test)
open Equator.Contact.Outer
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open PulseWord.Algebra
open scoped Pointwise

structure Price (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop where
  bounded : ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {A F : Set ℂ}, Sweep.Window A → Disjoint (closure A) (closure F) →
      ∃ C : ℝ, ∀ B : Set ℂ, Sweep.Window B → B ⊆ F →
        ∀ᶠ p in Light.mesh U, Patch.cost b (test t ω A) (test t ω B) p ≤ C
  soft : ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {A B : Set ℂ}, Sweep.Window A → Sweep.Window B → Disjoint (closure A) (closure B) →
      ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧ ∀ᶠ j in Light.mesh U,
        let ρ := Patch.joint b (test t ω A) (test t ω B) j
        Soft ρ (Mutual.product ρ) C p

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
    {b : ℕ → Length.Band} {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}

theorem Price.shift (h : Price b t U) (s : ℝ) : Price b (fun i => t i+s) U where
  bounded := by
    intro ω hω A F ha hd
    obtain ⟨C,hC⟩ := h.bounded ω hω (window_shift s ha) (closure_gap_shift s hd)
    refine ⟨C,fun B hb hB => ?_⟩
    rw [test_shift,test_shift]
    exact hC _ (window_shift s hb) (image_mono hB)
  soft := by
    intro ω hω A B ha hb hd
    rw [test_shift,test_shift]
    exact h.soft ω hω (window_shift s ha) (window_shift s hb) (closure_gap_shift s hd)

variable {A B F : Set ℂ}

theorem Pairs.bound [V.NeBot] (h : Pairs b Ω M t V) (hV : V ≤ Light.mesh U)
    (hp : Price b t U) (hΩ : ‖Ω‖ = 1)
    (ha : IsOpen A) (ha' : Sweep.Window A) (hf : IsClosed F) (hd : Disjoint (closure A) F) :
    ∃ C : ℝ, ∀ B : Set ℂ, IsOpen B → Sweep.Window B → B ⊆ F →
      FiniteInfo Ω (M A) (M B) ∧ mutualInfo Ω (M A) (M B) ≤ C := by
  obtain ⟨ω,hω⟩ := ae_mem_cell.exists
  let w : ℕ → Circle × ℂ := fun _ => ω
  obtain ⟨C,hC⟩ := hp.bounded w (fun _ => hω) ha' (F := F) (by rwa [hf.closure_eq])
  refine ⟨C,fun B hb hb' hB => ?_⟩
  have hs := h w (fun _ => hω) ha ha' hb hb' (hd.mono_right (closure_minimal hB hf))
  have hu := (hC _ hb' hB).filter_mono hV
  have hp := Patch.positive b (test t w A) (test t w B)
  have hn := Patch.normalized b (test t w A) (test t w B)
  have hi := hs.finite hp hn hΩ hu
  refine ⟨hi,le_of_not_gt fun hx => ?_⟩
  obtain ⟨_,hlt,hle⟩ := ((hs.lower hp hn hi hx).and hu).exists
  exact hlt.not_ge hle

theorem Pairs.finite [V.NeBot] (h : Pairs b Ω M t V) (hV : V ≤ Light.mesh U)
    (hp : Price b t U) (hΩ : ‖Ω‖ = 1) (ha : IsOpen A) (ha' : Sweep.Window A)
    (hb : IsOpen B) (hb' : Sweep.Window B) (hd : Disjoint (closure A) (closure B)) :
    FiniteInfo Ω (M A) (M B) := by
  obtain ⟨_,he⟩ := h.bound hV hp hΩ ha ha' isClosed_closure hd
  exact (he B hb hb' subset_closure).1

theorem Enlargement.upper [V.NeBot] (h : Enlargement b Ω M t V) (hP : Pairs b Ω M t V)
    (hV : V ≤ Light.mesh U) (hp : Price b t U) (hΩ : ‖Ω‖ = 1)
    {ω : ℕ → Circle × ℂ} (hω : ∀ i, (ω i).2 ∈ cell)
    {A B X Y : Set ℂ} (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hx : IsOpen X) (hx' : Sweep.Window X) (hy : IsOpen Y) (hy' : Sweep.Window Y)
    (hi : closure A ⊆ X) (hj : closure B ⊆ Y) (hd : Disjoint (closure X) (closure Y))
    {y : ℝ} (he : mutualInfo Ω (M X) (M Y) < y) :
    ∀ᶠ i in V, Patch.cost b (test t ω A) (test t ω B) i < y := by
  obtain ⟨p,C,hp₀,hC,hs⟩ := hp.soft _ hω ha hb
    (hd.mono (hi.trans subset_closure) (hj.trans subset_closure))
  exact eventually_lt hΩ (Patch.positive b _ _) (Patch.normalized b _ _)
    hp₀ hC (hs.filter_mono hV) (h ω hω ha hb hx hx' hy hy' hi hj hd)
    (hP.finite hV hp hΩ hx hx' hy hy' hd) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
