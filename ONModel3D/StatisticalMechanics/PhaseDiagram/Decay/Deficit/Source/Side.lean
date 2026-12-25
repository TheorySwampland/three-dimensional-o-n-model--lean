module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Record

/-! The lower bound of the three-point function with both ordinary ends on the same
side of the double label, discovery/front.md (2). The two-sided bound of
twoplane/regular.md (2) is carried to one side by the triangle inequality of the
tables: two ends in different caps are joined through ends which lie in a
common cap with each of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open Tensor (shell)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The sites of a box beyond the face `c * R` of the axis `k` with the sign `s`. -/
def cap (c : ℝ) (L R : ℕ) (k : Fin 3) (s : ℤˣ) : Finset Site :=
  (box (L * R)).filter fun u => c * R ≤ ((s : ℤ) * u k : ℤ)

theorem mem_cap {c : ℝ} {L R : ℕ} {k : Fin 3} {s : ℤˣ} {u : Site} :
    u ∈ cap c L R k s ↔ radius u ≤ L * R ∧ c * R ≤ ((s : ℤ) * u k : ℤ) := by
  rw [cap, Finset.mem_filter, radius_le]

theorem unit_sign (s : ℤˣ) : (s : ℤ) = 1 ∨ (s : ℤ) = -1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

theorem signed_radius (π : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ} (hε : ∀ a, ε a = 1 ∨ ε a = -1)
    (u : Site) : radius (signedPermutation π ε u) ≤ radius u := by
  refine radius_le_iff.mpr fun k => ?_
  have h := coord_le u (π k)
  rcases hε k with h1 | h1 <;> simpa [signedPermutation, h1] using h

theorem signed_injective (π : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) :
    Function.Injective (signedPermutation π ε) := by
  intro u v huv
  funext k
  have h := congrFun huv (π.symm k)
  simp only [signedPermutation, Equiv.apply_symm_apply] at h
  rcases hε (π.symm k) with h1 | h1 <;> rw [h1] at h <;> omega

/-- The sum of the three-point function over two sets of ends. -/
def pairs (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (U V : Finset Site) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ V, triple i j ν 0 u v

theorem pairs_mono (p : Profile i j ν) {U U' V V' : Finset Site} (hU : U ⊆ U') (hV : V ⊆ V') :
    pairs i j ν U V ≤ pairs i j ν U' V' :=
  (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hV
    fun _ _ _ => p.triple_nonneg _ _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg hU
      fun _ _ _ => Finset.sum_nonneg fun _ _ => p.triple_nonneg _ _ _)

theorem pairs_nonneg (p : Profile i j ν) (U V : Finset Site) : 0 ≤ pairs i j ν U V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p.triple_nonneg _ _ _

/-- All caps carry the same sum. -/
theorem pairs_cap (h : BoundaryState β ν) (hij : i ≠ j) (c : ℝ) (L R : ℕ) (k l : Fin 3)
    (s t : ℤˣ) : pairs i j ν (cap c L R k s) (cap c L R k s) ≤
      pairs i j ν (cap c L R l t) (cap c L R l t) := by
  have p := profile h hij
  let π := Equiv.swap l k
  let ε : Fin 3 → ℤ := fun _ => (t * s : ℤˣ)
  have hε (a : Fin 3) : ε a = 1 ∨ ε a = -1 := unit_sign _
  have hi := signed_injective π hε
  have hm {u : Site} (hu : u ∈ cap c L R k s) : signedPermutation π ε u ∈ cap c L R l t := by
    rw [mem_cap] at hu ⊢
    refine ⟨(signed_radius π hε u).trans hu.1, hu.2.trans_eq ?_⟩
    congr 1
    simp only [signedPermutation, π, ε, Equiv.swap_apply_left, Units.val_mul]
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have he : pairs i j ν (cap c L R k s) (cap c L R k s) =
      pairs i j ν ((cap c L R k s).image (signedPermutation π ε))
        ((cap c L R k s).image (signedPermutation π ε)) := by
    unfold pairs
    rw [Finset.sum_image hi.injOn]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_image hi.injOn]
    exact Finset.sum_congr rfl fun v _ => (triple_symm h π hε u v).symm
  rw [he]
  exact pairs_mono p (Finset.image_subset_iff.mpr fun u hu => hm hu)
    (Finset.image_subset_iff.mpr fun u hu => hm hu)

/-- Two caps of different axes have a common part which carries the full mass. -/
theorem cap_mass (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (C₀ : ℝ) :
    ∃ (c₁ κ : ℝ) (R₀ : ℕ), 0 < c₁ ∧ 0 < κ ∧ ∀ (c : ℝ) (L R : ℕ), c ≤ c₁ → 2 ≤ L → R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ (k l : Fin 3) (s t : ℤˣ), k ≠ l →
        κ * R ^ 3 * axial i j ν R ≤ ∑ d ∈ cap c L R k s ∩ cap c L R l t, charge i j 1 ν d := by
  have p := profile h hij
  obtain ⟨K, R₁, hK, -, hcomp⟩ := record_comparable h hij hρ C₀ 512
  obtain ⟨ε₀, hε₀, hn⟩ := p.near K
  let e := min ε₀ 1
  have he : 0 < e := lt_min hε₀ one_pos
  have he₁ : e ≤ 1 := min_le_right _ _
  refine ⟨e / 6, (e / 3) ^ 3 / 2, max R₁ (max 256 ⌈6 / e⌉₊), by positivity, by positivity,
    fun c L R hc hL hR hrec k l s t hkl => ?_⟩
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR₂ : 6 ≤ e * R := by
    have h1 : ((⌈6 / e⌉₊ : ℕ) : ℝ) ≤ R := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have h2 := (Nat.le_ceil (6 / e)).trans h1
    rwa [div_le_iff₀' he] at h2
  have hR₀ : (0:ℝ) < R := by
    by_contra hh
    have : (R:ℝ) = 0 := le_antisymm (not_lt.mp hh) (Nat.cast_nonneg _)
    rw [this] at hR₂
    linarith
  have hR₆ : 256 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  let m := ⌊e * R / 3⌋₊
  have hm₁ : (m:ℝ) ≤ e * R / 3 := Nat.floor_le (by positivity)
  have hm₂ : e * R / 3 < m + 1 := Nat.lt_floor_add_one _
  have hm₃ : 3 * m ≤ R := by
    have : (3 * m : ℝ) ≤ R := by nlinarith
    exact_mod_cast this
  obtain ⟨π, hπk, hπl⟩ : ∃ π : Equiv.Perm (Fin 3), π k = 0 ∧ π l = 1 := by
    revert k l
    decide
  let σ : Fin 3 → ℤ := fun a => if a = k then s else t
  have hσ (a : Fin 3) : σ a = 1 ∨ σ a = -1 := by
    unfold σ
    split <;> exact unit_sign _
  let o : Site := Pi.single 1 (2 * m : ℤ)
  let g (w : Site) : Site := signedPermutation π σ (axis R + (o + w))
  have hg : Function.Injective g := fun a b hab =>
    add_left_cancel (add_left_cancel (signed_injective π hσ hab))
  have ho : radius o = 2 * m := by
    have h1 : o 1 = 2 * (m:ℤ) := Pi.single_eq_same _ _
    refine le_antisymm (radius_le_iff.mpr fun a => ?_) ?_
    · by_cases ha : a = 1
      · rw [ha, h1]; omega
      · simp [o, Pi.single_eq_of_ne ha]
    · have := coord_le o 1
      rw [h1] at this
      omega
  have hmem {w : Site} (hw : w ∈ box m) : g w ∈ cap c L R k s ∩ cap c L R l t := by
    have hw' : radius w ≤ m := radius_le.mpr hw
    have h0 := coord_le w 0
    have h1 := coord_le w 1
    have hr : radius (g w) ≤ L * R := by
      refine (signed_radius π hσ _).trans ?_
      refine (radius_add _ _).trans ?_
      have h2 := radius_add o w
      have h3 := Nat.mul_le_mul_right R hL
      rw [radius_axis]
      omega
    have hcR : c * R ≤ e * R / 6 := by
      calc c * R ≤ e / 6 * R := mul_le_mul_of_nonneg_right hc hR₀.le
        _ = _ := by ring
    have hmc : c * R ≤ (m:ℝ) := by linarith
    have hv0 : (axis R + (o + w)) 0 = (R:ℤ) + w 0 := by simp [axis, o]
    have hv1 : (axis R + (o + w)) 1 = 2 * (m:ℤ) + w 1 := by simp [axis, o]
    rw [Finset.mem_inter, mem_cap, mem_cap]
    refine ⟨⟨hr, hmc.trans ?_⟩, ⟨hr, hmc.trans ?_⟩⟩
    · have h3 : (s:ℤ) * g w k = (R:ℤ) + w 0 := by
        simp only [g, signedPermutation, σ, hπk, ite_true]
        rw [hv0, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
      rw [h3]
      exact_mod_cast (by omega : (m:ℤ) ≤ (R:ℤ) + w 0)
    · have h3 : (t:ℤ) * g w l = 2 * (m:ℤ) + w 1 := by
        simp only [g, signedPermutation, σ, hπl, ite_eq_right hkl.symm]
        rw [hv1, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
      rw [h3]
      exact_mod_cast (by omega : (m:ℤ) ≤ 2 * (m:ℤ) + w 1)
  have hval (w : Site) (hw : w ∈ box m) : axial i j ν R / 2 ≤ charge i j 1 ν (g w) := by
    have hw' : radius w ≤ m := radius_le.mpr hw
    rw [show g w = signedPermutation π σ (axis R + (o + w)) from rfl, charge_symm h π hσ]
    refine hn R (o + w) (by omega) ?_ ?_
    · exact (hcomp R hR₁ hrec (R / 256) (by omega) (by omega)).1
    · have h2 := radius_add o w
      have h3 : ((radius (o + w) : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (by omega : _ ≤ 3 * m)
      have h4 : e * R ≤ ε₀ * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR₀.le
      linarith
  have hcard : (e / 3) ^ 3 * (R:ℝ) ^ 3 ≤ (box m).card := by
    rw [Product.card_box, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hgR := p.pos R
  calc (e / 3) ^ 3 / 2 * R ^ 3 * axial i j ν R
      = (e / 3) ^ 3 * (R:ℝ) ^ 3 * (axial i j ν R / 2) := by ring
    _ ≤ (box m).card * (axial i j ν R / 2) := by gcongr
    _ ≤ ∑ w ∈ box m, charge i j 1 ν (g w) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hval
    _ = ∑ d ∈ (box m).image g, charge i j 1 ν d := (Finset.sum_image hg.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun w hw => hmem hw) fun _ _ _ => p.charge_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
