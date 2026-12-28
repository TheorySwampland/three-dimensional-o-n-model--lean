module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting

public import Mathlib.Data.Nat.Pairing

/-!
# Transporting signed collision tails to point splitting

The cutoff index is sent to infinity after the mesh limit. Interleaving
a bad sequence for each bad cutoff would give a single growing schedule
violating the assumed lattice bound. No uniformity in the schedule is
needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Stencil

theorem tail_diagonal {u : ℕ → Spacing → ℕ+ → ℝ} {g : ℕ → ℝ → ℝ}
    (hr : ∀ j t, Tendsto (u j t) atTop (𝓝 (g j (Real.sqrt 2 * t.val))))
    (hd : ∀ (t : ℕ → Spacing) (R : ℕ → ℕ+), Vanishing t → Tendsto R atTop atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ k in atTop, |u j (t k) (R k)| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ r : ℝ in 𝓝[>] 0, |g j r| < ε := by
  intro ε hε
  by_contra! hbad
  obtain ⟨j, hj, hfail⟩ := exists_seq_forall_of_frequently hbad
  have hp : 0 < Real.sqrt 2 := by positivity
  have hsel (k i : ℕ) : ∃ (t : Spacing) (R : ℕ+),
      t.val ≤ 1 / ((k : ℝ) + 1) ∧ k ≤ R.val ∧ ε / 2 < |u (j i) t R| := by
    have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 / ((k : ℝ)+1) * Real.sqrt 2 :=
      (eventually_mem_set.mpr self_mem_nhdsWithin).and
        ((eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨r, hb, hr', hrk⟩ := ((hfail i).and_eventually ha).exists
    let t : Spacing := ⟨r / Real.sqrt 2, div_pos hr' hp⟩
    have he : Real.sqrt 2 * t.val = r := mul_div_cancel₀ _ hp.ne'
    have hlim := (hr (j i) t).abs
    rw [he] at hlim
    obtain ⟨R, hR, hl⟩ := ((tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop k)).and
      (hlim.eventually_const_lt ((half_lt_self hε).trans_le hb))).exists
    exact ⟨t, R, ((div_lt_iff₀ hp).mpr hrk).le, hR, hl⟩
  choose t R ht hR he using fun k => hsel k (Nat.unpair k).1
  have ht' : Vanishing t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (t k).property.le) ht
  have hR' : Tendsto R atTop atTop := by
    refine tendsto_atTop.mpr fun s => ?_
    filter_upwards [eventually_ge_atTop s.val] with k hk using
      (PNat.coe_le_coe _ _).mp (hk.trans (hR k))
  obtain ⟨i, hi⟩ := (hj.eventually (hd t R ht' hR' _ (half_pos hε))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp hi
  have hlarge := he (Nat.pair i N)
  rw [Nat.unpair_pair] at hlarge
  exact hlarge.not_ge (hN _ (Nat.right_le_pair i N)).le

end Stencil

open ContactGrid (lattice)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {D : Calibration} {n : ℕ}
variable {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}
    {mask : ℕ → Config 2 (n+1) → ℝ}

private theorem reindex_lattice (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : Spacing) (k : ℕ) (R : ℕ → ℕ+)
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (m : Config 2 (n+1) → ℝ) :
    lattice ν Δ B z D a k (fun _ => .growing R) f A m =
      lattice ν Δ B z D a 0 (fun _ => .growing (fun _ => R k)) f A m := by
  unfold lattice
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
  have he := word_reindexSlot (ν := ν) (Δ := Δ) (B := B) (z := z) (D := D)
    (fun _ => k) 0 a (ContactGrid.slots (fun _ => .growing R) l b)
  simp only [ContactGrid.slots, Fin.comp_cons] at he
  have hu : reindexSlot (fun _ => k) ∘ Slot.spin ∘ l = Slot.spin ∘ l := rfl
  rw [hu] at he
  unfold ContactGrid.slots
  rw [← he]
  rfl

/-- The signed cutoff bound for growing lattice widths suffices for
the continuum insertion, with the same order of the two limits. -/
theorem splitTail_of_growing (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hm : ∀ m (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
      G m (.inl ∘ l) y = K m l y)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hmask : ∀ j, Continuous (mask j))
    (hl : ∀ a, Vanishing a → ∀ R : ℕ → ℕ+, Fits D a (.growing R) →
      LatticeTail ν Δ B z D a (fun _ => .growing R) f A mask) :
    SplitTail G Δ B f A mask := by
  let g (j : ℕ) (r : ℝ) := ∫ p : Point 2 × Config 2 n,
    (1 - mask j (Fin.cons p.1 p.2)) * splitDensity G Δ B f A r p
  let u (j : ℕ) (t : Spacing) (R : ℕ+) := lattice ν Δ B z D (ratioMesh t R)
    0 (fun _ => .growing (fun _ => R)) f A (fun y => 1 - mask j y)
  apply Stencil.tail_diagonal (u := u) (g := g)
  · intro j t
    have hrow := ContactGrid.lattice_fixed_tendsto hν hS h hD t hf hA
      (show Continuous (fun y => 1 - mask j y) from continuous_const.sub (hmask j))
    have hh : 0 < Real.sqrt 2 * t.val := mul_pos (by positivity) t.property
    have he : g j (Real.sqrt 2 * t.val) =
        ∫ p : Point 2 × Config 2 n, (1 - mask j (Fin.cons p.1 p.2)) *
          magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) p := by
      refine integral_congr_ae ?_
      filter_upwards [splitDensity_ae_magnetic (Δ := Δ) (B := B) hm f A hh] with p hp
      rw [hp]
    rw [he]
    exact hrow
  · intro t R ht hR ε hε
    let a := fun k => ratioMesh (t k) (R k)
    have hfit : Fits D a (.growing R) :=
      ⟨hR, ht.congr fun k => (Stencil.mesh_mul (t k) (R k)).symm⟩
    filter_upwards [hl a (Stencil.mesh_vanishing ht R) R hfit ε hε] with j hj
    filter_upwards [hj] with k hk
    rwa [reindex_lattice] at hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
