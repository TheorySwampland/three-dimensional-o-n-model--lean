module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Tail

/-! Use the same two scales in the continuum and on the lattice. The cutoff
selected for the magnetic diagonals may depend on the center cutoff and
the test word but precedes the limit in mesh or splitting width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open ContactGrid (lattice lattice_sub)

/-- Omission of the magnetic diagonal band, at a fixed distance from
the stress center. -/
def LatticeBand (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing)
    (W : Part → Width) {n : ℕ} (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) : Prop :=
  ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ r in atTop, ∀ᶠ k in atTop,
    |lattice ν Δ B z D (a k) k W f A (magneticBand n j r)| < ε

variable {n : ℕ} {a : ℕ → Spacing} {W : Part → Width}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {r : ℕ → ℕ}

theorem LatticeTail.joint (hc : LatticeTail ν Δ B z D a W f A (centerMask n))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hr : ∀ j : ℕ, ∀ᶠ k in atTop,
      |lattice ν Δ B z D (a k) k W f A (magneticBand n j (r j))| < 1 / ((j : ℝ) + 1)) :
    LatticeTail ν Δ B z D a W f A (fun j => jointMask n j (r j)) := by
  intro ε hε
  filter_upwards [hc (ε/2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos hε)]
    with j hj hj'
  filter_upwards [hj, hr j] with k hk hk'
  have hsub := lattice_sub ν Δ B z D (a k) k W hf hA
  rw [magneticBand_eq_sub, hsub] at hk'
  rw [hsub (fun _ => 1) (centerMask n j)] at hk
  rw [hsub (fun _ => 1), ← sub_add_sub_cancel _
    (lattice ν Δ B z D (a k) k W f A (centerMask n j))]
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add hk (hk'.trans_le hj')).trans_eq (add_halves ε))

/-- Select a single band after the two stress-center estimates. -/
theorem exists_joint_mask (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hi : ∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h))
    (hs : SplitTail G Δ B f A (centerMask n)) (hs' : SplitBand G Δ B f A)
    (hl : LatticeTail ν Δ B z D a W f A (centerMask n)) (hl' : LatticeBand ν Δ B z D a W f A) :
    ∃ r : ℕ → ℕ, (∀ j, j ≤ r j) ∧ CutsCollision (fun j => jointMask n j (r j)) ∧
      SplitTail G Δ B f A (fun j => jointMask n j (r j)) ∧
      LatticeTail ν Δ B z D a W f A (fun j => jointMask n j (r j)) := by
  choose r hr hsr hlr using fun j : ℕ =>
    ((eventually_ge_atTop j).and ((hs' j (1 / ((j : ℝ) + 1)) (by positivity)).and
      (hl' j (1 / ((j : ℝ) + 1)) (by positivity)))).exists
  exact ⟨r, hr, jointMask_cuts n r, hs.joint hi hsr, hl.joint hf hA hlr⟩

/-- Restore the two kinds of deleted neighborhoods on both sides of
the Riemann limit at a fixed mesh schedule. -/
theorem tendsto_smeared_of_band (hS : IsRawField S) (ha : Vanishing a)
    (h : Separated ν Δ B z D (correlations G) a) (hw : ∀ c, Fits D a (W c))
    (hg : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (hp : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hs : SplitTail G Δ B f A (centerMask n)) (hs' : SplitBand G Δ B f A)
    (hl : LatticeTail ν Δ B z D a W f A (centerMask n)) (hl' : LatticeBand ν Δ B z D a W f A) :
    Tendsto (fun k => smeared ν S Δ B z D (a k) k W f A) atTop (𝓝 (T n f A)) := by
  obtain ⟨r, _, hm, hsplit, hlat⟩ :=
    exists_joint_mask hf hA (hi.limit n f hf A hA).1 hs hs' hl hl'
  exact hlat.tendsto hsplit hm hS ha h hw hg hi hp hb hf hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
