module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Sharp
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Reflect

/-! Shapes under the motions of the lattice, side by side, and the pointwise bound of their
values, item 7 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R n m : ℕ} {κ : Fin n → Bool} {w : Fin n → ℝ} {κ' : Fin m → Bool} {w' : Fin m → ℝ} {τ r : ℝ}
  {a : Fin n → Atom} {a' : Fin m → Atom} {θ : Site → Site} {x : Site}

theorem isDouble_flip (a : Atom) : a.flip.isDouble = a.isDouble := by cases a <;> rfl

theorem isDouble_push (θ : Site → Site) (a : Atom) : (a.push θ).isDouble = a.isDouble := by
  cases a <;> rfl

theorem Shape.push (h : Shape κ w τ R a) (hθ : Isometry θ) :
    Shape κ w τ R fun k => (a k).push θ where
  kind k := (isDouble_push θ _).trans (h.kind k)
  weight k := (weight_push θ _).trans (h.weight k)
  apart k l hkl x hx y hy := by
    obtain ⟨x',hx',rfl⟩ := region_push hx
    obtain ⟨y',hy',rfl⟩ := region_push hy
    rw [hθ.dist_eq]
    exact h.apart k l hkl x' hx' y' hy'

theorem Shape.flip (h : Shape κ w τ R a) : Shape κ w τ R fun k => (a k).flip where
  kind k := (isDouble_flip _).trans (h.kind k)
  weight k := (weight_flip _).trans_le (h.weight k)
  apart k l hkl x hx y hy := by
    rw [region_flip] at hx hy
    exact h.apart k l hkl x hx y hy

theorem mirrored_ofFn (θ : Site → Site) (a : Fin n → Atom) :
    mirrored θ (List.ofFn a) = List.ofFn fun k => ((a k).push θ).flip := by
  rw [mirrored,List.map_ofFn]
  rfl

theorem push_ofFn (θ : Site → Site) (a : Fin n → Atom) :
    (List.ofFn a).map (Atom.push θ) = List.ofFn fun k => (a k).push θ := by
  rw [List.map_ofFn]
  rfl

theorem region_mirrored {k : Fin n} (hx : x ∈ ((a k).push θ).flip.region) :
    ∃ y ∈ (a k).region, θ y = x := by
  rw [region_flip] at hx
  exact region_push hx

/-- Two shapes side by side. -/
theorem Shape.append (h : Shape κ w τ R a) (h' : Shape κ' w' τ R a')
    (hd : ∀ k l, ∀ x ∈ (a k).region, ∀ y ∈ (a' l).region, τ * R ≤ dist x y) :
    Shape (Fin.append κ κ') (Fin.append w w') τ R (Fin.append a a') where
  kind k := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left] using h.kind k
    · simpa only [Fin.append_right] using h'.kind k
  weight k := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left] using h.weight k
    · simpa only [Fin.append_right] using h'.weight k
  apart k l := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact fun hkl => h.apart k l fun h => hkl (h ▸ rfl)
    · exact fun _ x hx y hy => hd k l x hx y hy
    · intro _ x hx y hy
      rw [dist_comm]
      exact hd l k y hy x hx
    · exact fun hkl => h'.apart k l fun h => hkl (h ▸ rfl)

theorem Shape.price_append : Shape.price (Fin.append κ κ') (Fin.append w w') τ = Shape.price κ w τ * Shape.price κ' w' τ := by
  simp only [Shape.price,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem append_nonneg (hw : ∀ k, 0 ≤ w k) (hw' : ∀ k, 0 ≤ w' k) :
    ∀ k, 0 ≤ (Fin.append w w' : Fin (n + m) → ℝ) k := fun k => by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using hw k
  · simpa only [Fin.append_right] using hw' k

theorem unit_pos (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (b : Bool) :
    0 < unit i j ν R b := by
  have p := Growth.profile h hij
  unfold unit
  split_ifs
  · exact p.double_pos R
  · exact Real.sqrt_pos.mpr (p.pos R)

/-- The pointwise bound of a label. -/
theorem norm_atom_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (a : Atom)
    (σ : SpinConfiguration N) : ‖a.value i j ν R σ‖ ≤ a.weight / unit i j ν R a.isDouble := by
  have hu := unit_pos h hij R a.isDouble
  rw [Atom.value_eq,norm_div,Complex.norm_real,Real.norm_of_nonneg hu.le]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  rw [← a.sum_coefficient]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have h1 := Growth.norm_coord_le hij (σ x)
  have h2 (s : Bool) (z : ℂ) : ‖signed s z‖ = ‖z‖ := by
    cases s
    · exact RCLike.norm_conj z
    · rfl
  rw [Mark.value,h2]
  split_ifs
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h1
  · exact h1

theorem Shape.norm_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (ha : Shape κ w τ R a)
    (σ : SpinConfiguration N) :
    ‖value i j ν R (List.ofFn a) σ‖ ≤ ∏ k, (w k / unit i j ν R (κ k)) := by
  rw [value,List.map_ofFn,List.prod_ofFn,norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  refine (norm_atom_le h hij R (a k) σ).trans ?_
  rw [ha.kind k]
  exact div_le_div_of_nonneg_right (ha.weight k) (unit_pos h hij R _).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
