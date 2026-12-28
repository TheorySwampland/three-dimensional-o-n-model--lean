module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Relative translation disks for finite products of bounded local readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate)

variable {m : ℕ} {a : Spacing} {δ : ℝ} {n : Normal} {r : ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Fin m → Observable}
  {x : Fin m → Site} {S : Finset (Fin m)} {d p : ℤ}

/-- Product of the readings on one side of a cut. -/
def group (X : Fin m → Observable) (x : Fin m → Site) (S : Finset (Fin m)) : Observable :=
  fun σ => ∏ i ∈ S, X i (translate (x i) σ)

/-- Expectation of the entire product. -/
def productWord (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Fin m → Observable)
    (x : Fin m → Site) : ℝ :=
  ∫ σ, ∏ i, X i (translate (x i) σ) ∂ν.toMeasure

def support (x : Fin m → Site) (S : Finset (Fin m)) (r : ℕ) : Set Site :=
  ⋃ i ∈ (S : Set (Fin m)), (x i + ·) '' (box r : Set Site)

theorem finite_support (x : Fin m → Site) (S : Finset (Fin m)) (r : ℕ) :
    (support x S r).Finite :=
  S.finite_toSet.biUnion fun _ _ => (box r).finite_toSet.image _

theorem group_bounded (hX : ∀ i, IsBoundedObservable (X i)) (x : Fin m → Site)
    (S : Finset (Fin m)) : IsBoundedObservable (group X x S) := by
  have he : group X x S = fun σ => ∏ i : S, X i (translate (x i) σ) := by
    funext σ
    exact Finset.prod_subtype S (fun _ => .rfl) _
  rw [he]
  exact IsBoundedObservable.prod (fun i : S => fun σ => X i (translate (x i) σ))
    (fun i => (hX i).translate _)

theorem group_local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box r : Set Site))
    (x : Fin m → Site) (S : Finset (Fin m)) :
    IsLocalL2 ν.toMeasure (support x S r) (group X x S) := by
  obtain ⟨hm, C, hC⟩ := group_bounded hX x S
  refine ⟨hm, MemLp.of_bound hm.aestronglyMeasurable C (.of_forall ?_), ?_⟩
  · intro σ
    simpa only [Real.norm_eq_abs] using hC σ
  · intro σ τ h
    refine Finset.prod_congr rfl fun i hi => hs i fun y hy => ?_
    exact h (x i + y) (Set.mem_iUnion₂.mpr ⟨i, hi, y, hy, rfl⟩)

private theorem height (n : Normal) {y : Site} (hy : y ∈ box r) :
    -(2 * (r : ℤ)) ≤ n.ht y ∧ n.ht y ≤ 2 * (r : ℤ) := by
  have hb := n.bound y
  rw [dist_zero_right] at hb
  have he := abs_le.mp (hb.trans
    (mul_le_mul_of_nonneg_left (mem_box_norm.mp hy) (by norm_num)))
  exact_mod_cast he

theorem Levels.high_support (h : Levels a δ n x S d p) (hr : 16 * a.val * r ≤ δ) :
    support x S r ⊆ {y | d ≤ n.ht y} := by
  intro z hz
  obtain ⟨i, hi, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hz
  change d ≤ n.ht (x i + y)
  rw [map_add]
  have := h.high i hi
  have := (height n hy).1
  have := h.rad hr
  omega

theorem Levels.low_support (h : Levels a δ n x S d p) (hr : 16 * a.val * r ≤ δ) :
    support x Sᶜ r ⊆ {y | n.ht y ≤ d - 2 * p} := by
  intro z hz
  obtain ⟨i, hi, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hz
  change n.ht (x i + y) ≤ d - 2 * p
  rw [map_add]
  have := h.low i (Finset.mem_compl.mp hi)
  have := (height n hy).2
  have := h.rad hr
  omega

theorem shift_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Fin m → Observable)
    (x : Fin m → Site) (S : Finset (Fin m)) (v : Site) (j : ℤ) :
    productWord ν X (x + j • fun i => if i ∈ S then v else 0) =
      ∫ σ, group X x S (translate (j • v) σ) * group X x Sᶜ σ ∂ν.toMeasure := by
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  dsimp only [group]
  rw [← Finset.prod_mul_prod_compl S]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
    (Finset.prod_congr rfl fun i hi => ?_)
  · apply congrArg (X i)
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, ite_eq_left hi, translate, add_left_comm (x i) _ y,
      add_assoc]
  · simp only [Pi.add_apply, Pi.smul_apply, ite_eq_right (Finset.mem_compl.mp hi), smul_zero, add_zero]

/-- A reflection square bound on each group gives a holomorphic disk in the
full product. The same argument also applies to a group with no readings. -/
theorem Levels.cutDisk (h : Levels a δ n x S d p) (hr : 16 * a.val * r ≤ δ)
    (hν : IsReflectionPositiveState ν.toMeasure) (hX : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box r : Set Site)) {M : ℝ}
    (hhi : reflect n ν.toMeasure d (group X x S) (group X x S) ≤ M)
    (hlo : reflect n ν.toMeasure (d - 2 * p) (group X x Sᶜ) (group X x Sᶜ) ≤ M) :
    Chart.CutDisk a (productWord ν X) x (fun i => if i ∈ S then n.v else 0) (δ / 16) M := by
  obtain ⟨H, hd, hb, he⟩ := translate_disk n hν (finite_support x S r)
    (finite_support x Sᶜ r) (h.high_support hr) (h.low_support hr)
    (group_local ν hX hs x S) (group_local ν hX hs x Sᶜ) a.property h.lower
  refine ⟨H, hd, fun z hz => (hb z hz).trans (by linarith), fun j hj => ?_⟩
  rw [he j hj, shift_word]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
