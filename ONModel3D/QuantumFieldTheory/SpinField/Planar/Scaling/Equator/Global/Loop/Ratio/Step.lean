module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Tail

/-! Only the two positive-base openings are passed through the
mesh limit. A bound on their sum controls all finer meshes, with
no identification of an individual touching lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Lattice (angle_pos angle_small)


namespace Measurement

variable {S : Finset Sweep.Site → ℝ} {I : Set ℝ} {r : ℕ → ℝ}
    {κ M A : ℝ} {n l : ℕ} (a : Measurement S r I)

def openings (n : ℕ) (κ : ℝ) : ℝ :=
  let u := Loop.arc n
  a.D κ (u/2) (u/2) u + a.D κ (u/2) (u/2) (u/2)

theorem step (hb : SiteBound S M) (hκ : κ ∈ I) (hn : 0 < n) :
    a.reading n κ - a.reading (2*n) κ = 16*n * a.openings n κ := by
  have hu := angle_pos hn
  have hu' := angle_small hn
  have hx := half_pos hu
  have hs : Slot (Loop.arc n/2) (Loop.arc n/2) (Loop.arc n) :=
    ⟨hx.le,hx,hu.le,by linarith,by linarith⟩
  have hs' : Slot (Loop.arc n/2) (Loop.arc n/2) (Loop.arc n/2) :=
    ⟨hx.le,hx,hx.le,by linarith,by linarith⟩
  refine tendsto_nhds_unique_of_eventuallyEq
    ((a.fixed_limit hb hκ hn).sub (a.fixed_limit hb hκ (by positivity : 0 < 2*n)))
    (((specialize hκ (a.piece κ hκ _ _ _ hs)).add
      (specialize hκ (a.piece κ hκ _ _ _ hs'))).const_mul (16*(n:ℝ))) ?_
  filter_upwards [a.large.eventually (eventually_gt_atTop 0)] with j hj
  exact Lattice.step S (a.gap hκ hj) hn

def Budget (A : ℝ) :=
  0 ≤ A ∧ ∀ᶠ n in atTop, ∀ κ ∈ I, a.openings n κ ≤ A * loss n

theorem of_tangent {g : ℝ → ℝ → ℝ} (hA : 0 ≤ A)
    (hg : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ κ ∈ I,
      0 ≤ g κ u ∧ g κ u ≤ A * (u^2 * log (exp 1 / u)) ∧
      a.D κ (u/2) (u/2) u + a.D κ (u/2) (u/2) (u/2) = g κ u - g κ (u/2)) :
    a.Budget A := by
  refine ⟨hA,?_⟩
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  filter_upwards [arc_tendsto.eventually hg, ht.eventually (arc_tendsto.eventually hg)] with n hn hn' κ hκ
  rw [openings, (hn κ hκ).2.2, ← Lattice.half_angle n]
  exact (sub_le_self _ (hn' κ hκ).1).trans (hn κ hκ).2.1

theorem uniform (hs : StripEntropy S M) (ha : a.Budget A) :
    ∀ᶠ n in atTop, ∀ l ≥ n, ∀ κ ∈ I,
      a.reading n κ - a.reading l κ ∈ Icc 0 (remainder A n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((nonnegative ha.1).and ha.2)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn' l hl κ hκ
  refine ⟨sub_nonneg.mpr (a.anti hs hκ hn' hl),
    bound (v := fun k => a.reading k κ) hn' hl
      (fun _ _ hi hj => a.anti hs hκ (hn'.trans_le hi) hj)
      (fun _ hj => (hN _ (hn.trans hj)).1) ?_⟩
  intro j hj
  rw [a.step hs.site hκ (hn'.trans_le hj)]
  exact mul_le_mul_of_nonneg_left ((hN _ (hn.trans hj)).2 κ hκ) (by positivity)

end Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio
end
