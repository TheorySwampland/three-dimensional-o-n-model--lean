module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Width

/-! A signed estimate on the deleted lattice configurations gives precisely
the missing convergence at contact. The width limit is taken first for
each fixed cutoff, in the same order as in the continuum splitting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

/-- A signed tail for a single stress with overlapping magnetic windows.
Widths may vary independently in the two parts. -/
def LatticeTail (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing)
    (W : Part → Width) {n : ℕ} (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (mask : ℕ → Config 2 (n+1) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ k in atTop,
    |ContactGrid.lattice ν Δ B z D (a k) k W f A (fun y => 1 - mask j y)| < ε

variable {n : ℕ} {a : ℕ → Spacing} {W : Part → Width}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {mask : ℕ → Config 2 (n+1) → ℝ}

namespace ContactGrid

theorem lattice_sub (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (b : Spacing) (k : ℕ) (W : Part → Width)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (m u : Config 2 (n+1) → ℝ) :
    lattice ν Δ B z D b k W f A (fun y => m y - u y) =
      lattice ν Δ B z D b k W f A m - lattice ν Δ B z D b k W f A u := by
  simp only [lattice, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
  have hs (w : Config 2 (n+1) → ℝ) := summable_weight b (compact_testWeight hf hA w l t)
    (word ν Δ B z D b k (slots W l t))
  rw [gridSum, gridSum, gridSum, ← (hs m).tsum_sub (hs u)]
  simp only [testWeight, sub_mul, mul_sub]

end ContactGrid

open ContactGrid (lattice)

/-- The same family of cutoffs is used in the two estimates. No norm
control of an absolute integral at a coinciding stress is assumed. -/
theorem LatticeTail.tendsto (hl : LatticeTail ν Δ B z D a W f A mask)
    (hs : SplitTail G Δ B f A mask) (hm : CutsCollision mask)
    (hS : IsRawField S) (ha : Vanishing a)
    (h : Separated ν Δ B z D (correlations G) a) (hw : ∀ c, Fits D a (W c))
    (hg : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (hp : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    Tendsto (fun k => smeared ν S Δ B z D (a k) k W f A) atTop (𝓝 (T n f A)) := by
  have ht : Tendsto (fun j => ContactGrid.integral G f A (mask j)) atTop (𝓝 (T n f A)) :=
    hs.tendsto hi hp hb hf hA hm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j, hj, hlim⟩ := ((hl (ε/2) (half_pos hε)).and
    (Metric.tendsto_nhds.mp ht (ε/4) (by positivity))).exists
  have htj := ContactGrid.tendsto_lattice ha h hw hg hf hA (hm j).1
    (ContactGrid.distinctSupport_of_cut (hm j).2)
  filter_upwards [hj, Metric.tendsto_nhds.mp htj (ε/4) (by positivity)] with k hk he
  have hdist : dist (smeared ν S Δ B z D (a k) k W f A)
      (lattice ν Δ B z D (a k) k W f A (mask j)) < ε/2 := by
    rw [Real.dist_eq, ContactGrid.smeared_eq_lattice ν Δ B z D hS _ _ W hf hA,
      ← ContactGrid.lattice_sub ν Δ B z D _ _ W hf hA]
    exact hk
  have hdist' := (dist_triangle _ _ _).trans_lt (add_lt_add he hlim)
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hdist hdist').trans_eq (by ring))

/-- Uniform control is needed for the omitted configurations only on
basic schedules. The calibrated width reduction then recovers all slots. -/
theorem contact_of_tails (hS : IsRawField S) (hD : Calibrated ν Δ B z D)
    (h : ∀ a, Vanishing a → Separated ν Δ B z D (correlations G) a)
    (hg : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (hp : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (ht : ∀ a, Vanishing a → ∀ w, Fits D a w → BasicWidth w →
      ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
        ∀ A, IsWindow A → ∃ mask : ℕ → Config 2 (n+1) → ℝ, CutsCollision mask ∧
          SplitTail G Δ B f A mask ∧ LatticeTail ν Δ B z D a (fun _ => w) f A mask)
    (ha : Vanishing a) : Contact ν S Δ B z D T a := by
  refine contact_of_basic hS hD ?_ ha
  intro b hb' w hw hw' n f hf A hA
  obtain ⟨mask, hm, hsplit, hlat⟩ := ht b hb' w hw hw' n f hf A hA
  exact hlat.tendsto hsplit hm hS hb' (h b hb') (fun _ => hw) hg hi hp hb hf hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
