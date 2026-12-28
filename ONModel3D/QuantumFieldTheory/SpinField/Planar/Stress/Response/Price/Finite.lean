module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Index

/-! Bounded physical positions give one deterministic coefficient bound
for every arity. The only probabilistic input here is endpoint
dependence of the finite table and of its exact local crops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Nets Trim)
open scoped Classical


section

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J}
    {ν : Grid.Law} {u : Test} {h a B c D R C E w : ℝ} {b : Spacing}

/-- A common bound for all slot weights and posterior prices. -/
structure Uniform (T : Grid.Table (I ⊕ Fin 2)) (u : Test)
    (h a B c D R C : ℝ) : Prop where
  spacing : 0 < h
  small : h ≤ 1
  rate : 0 < a
  envelope : 1 ≤ B
  center : |c| ≤ momentCost a B 2
  dimension : Grid.dimension (I ⊕ Fin 2) ≤ D
  radius : 1 ≤ R
  positions : ∀ i, ‖T.pos i‖ ≤ R
  positive : 0 < C
  motion : Chain.LocalBound (Probe.motion u) (Flux.boundary u.stream) 0 R C 0

def unitPrice (h a B D R C E : ℝ) : ℝ :=
  (h⁻¹ ^ 3 * (50000 * C * R ^ 3)) *
    (coefficient a B * (D + D) ^ 6 * Real.sqrt (Real.sqrt E))

theorem Uniform.nonneg (ht : Uniform T u h a B c D R C) (E : ℝ) :
    0 ≤ unitPrice h a B D R C E := by
  have hp := ht.spacing
  have hr := ht.radius
  have hq := ht.positive
  have hg := coefficient_pos ht.rate ht.envelope
  unfold unitPrice
  positivity

theorem Uniform.far (ht : Uniform T u h a B c D R C) (hn : n ≤ 3)
    (i : Fin n → I ⊕ Fin 2) (d : Fin n → Axis) {t : ℝ} (he : t ≤ E) :
    |Probe.physicalWeight T u h i d| * Probe.farPrice (I ⊕ Fin 2) a B c t ≤
      unitPrice h a B D R C E := by
  exact mul_le_mul (weight_bound ht.motion ht.positive ht.radius ht.spacing ht.small
    ht.positions hn i d)
    (farPrice_le ht.rate ht.envelope ht.center he (add_le_add ht.dimension ht.dimension))
    (by unfold Probe.farPrice; positivity)
    (by have := ht.positive; have := ht.radius; have := ht.spacing; positivity)

theorem Uniform.near (ht : Uniform T u h a B c D R C)
    {e : J ↪ I ⊕ Fin 2} (he : Trim T U e w) (hn : n ≤ 3)
    (i : Fin n → J) (d : Fin n → Axis) {t : ℝ} (hd : t ≤ E) :
    |Probe.physicalWeight U u h i d| * Probe.gapPrice (I ⊕ Fin 2) J a B c t ≤
      unitPrice h a B D R C E := by
  have hp (j : J) : ‖U.pos j‖ ≤ R := by rw [he.pos]; exact ht.positions _
  have hi := (dimension_le e).trans ht.dimension
  exact mul_le_mul (weight_bound ht.motion ht.positive ht.radius ht.spacing ht.small hp hn i d)
    (gapPrice_le ht.rate ht.envelope ht.center hd (add_le_add ht.dimension hi))
    (by unfold Probe.gapPrice; positivity)
    (by have := ht.positive; have := ht.radius; have := ht.spacing; positivity)

def Protected (T : Grid.Table (I ⊕ Fin 2)) (ν : Grid.Law) (b : Spacing)
    (u : Test) (h w E : ℝ) : Prop :=
  ∀ l, T.pos l ∈ Support.active u → ∀ δ, Nets.shellScale δ →
    Height.Endpoint.tv ν T.signal
      (Support.inner b (T.pos l) (δ*w)) (Support.exterior T b h (T.pos l) (δ*w)) ≤ E

theorem Uniform.long_tuple (ht : Uniform T u h a B c D R C)
    (hb : Probe.Bounds ν h a B T) (hs : Support.Inside T b h)
    (hw : 0 < w) (hd : ∀ δ, Nets.shellScale δ → 8*h ≤ δ*w)
    (hp : Protected T ν b u h w E)
    (hn : n ≤ 3) (hn' : 0 < n) (i : Fin n → I ⊕ Fin 2) :
    ∃ k : Fin n, (Function.Injective i ∧ ¬Chain.close T w n i) →
      ∀ d, |Probe.physicalWeight T u h i d| *
        Probe.farPrice (I ⊕ Fin 2) a B c
          (Trim.distance (Probe.normal T h) ν i d k) ≤ unitPrice h a B D R C E := by
  by_cases hi : Function.Injective i ∧ ¬Chain.close T w n i
  · by_cases hl : ∃ l, T.pos (i l) ∈ Support.active u
    · obtain ⟨l, hl⟩ := hl
      obtain ⟨δ, hδ, k, hk⟩ := Support.split_exists hn hw hi.2 l
      have hm : Support.Split (Probe.normal T h) w i l k δ := hk
      refine ⟨k, fun _ d => ht.far hn i d ?_⟩
      exact (hm.distance ν hs.normal (mul_pos (Support.shell_positive hδ) hw) (hd _ hδ)
        (fun j => (hb.signal j).measurable) (fun j d c => (hb.velocity j d c).measurable) d).trans
        (hp _ hl _ hδ)
    · push Not at hl
      refine ⟨⟨0,hn'⟩, fun _ d => ?_⟩
      have hz := Support.off_coefficient (X := T.pos ∘ i) hl d
      rw [Probe.physicalWeight, hz, mul_zero, abs_zero, zero_mul]
      exact ht.nonneg E
  · exact ⟨⟨0,hn'⟩, fun h => (hi h).elim⟩

theorem Uniform.omitted (ht : Uniform T u h a B c D R C)
    (hb : Probe.Bounds ν h a B T) (hs : Support.Inside T b h)
    (hw : 0 < w) (hd : ∀ δ, Nets.shellScale δ → 8*h ≤ δ*w)
    (hp : Protected T ν b u h w E) (hn : n ≤ 3) (hn' : 0 < n) :
    ∃ j : (Fin n → I ⊕ Fin 2) → Fin n,
      Probe.omittedPrice ν h a B T u c w j ≤ D^3 * (216 * unitPrice h a B D R C E) := by
  choose j hj using ht.long_tuple hb hs hw hd hp hn hn'
  refine ⟨j, ?_⟩
  unfold Probe.omittedPrice Probe.longTuplePrice
  convert weighted_sum (P := fun i => Function.Injective i ∧ ¬Chain.close T w n i)
    (f := fun i d => |Probe.physicalWeight T u h i d| *
      Probe.farPrice (I ⊕ Fin 2) a B c (Trim.distance (Probe.normal T h) ν i d (j i)))
    hn ht.dimension (ht.nonneg E) hj using 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Function.Injective i ∧ ¬Chain.close T w n i
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi]

def sumPrice (h a B D R C E : ℝ) : ℝ :=
  2 * (D^3 * (216 * unitPrice h a B D R C E))

theorem Uniform.selection (ht : Uniform T u h a B c D R C)
    (hb : Probe.Bounds ν h a B T) (hs : Support.Inside T b h)
    (hw : 0 < w) (hd : ∀ δ, Nets.shellScale δ → 8*h ≤ δ*w)
    (hp : Protected T ν b u h w E) :
    ∃ j : Probe.Selection (I ⊕ Fin 2),
      Probe.longPrice ν h a B T u c w j ≤ sumPrice h a B D R C E := by
  obtain ⟨j, hj⟩ := ht.omitted hb hs hw hd hp (by decide : 2 ≤ 3) (by decide)
  obtain ⟨k, hk⟩ := ht.omitted hb hs hw hd hp (le_refl 3) (by decide)
  exact ⟨⟨j,k⟩, (add_le_add hj hk).trans_eq (two_mul _).symm⟩

def localTV (T : Grid.Table (I ⊕ Fin 2)) (U : Grid.Table J) (ν : Grid.Law)
    (b : Spacing) (h w : ℝ) : ℝ :=
  Height.Endpoint.tv ν U.signal (Support.inner b (U.pos U.root) w)
    (Support.exterior T b h (U.pos U.root) w)

theorem Uniform.row (ht : Uniform T u h a B c D R C)
    (hb : Probe.Bounds ν h a B T) (hs : Support.Inside T b h)
    {e : J ↪ I ⊕ Fin 2} (he : Trim T U e (100*w)) (hw : 0 < w) (hd : 8*h ≤ w)
    (hp : localTV T U ν b h w ≤ E) (hn : n ≤ 3) :
    Probe.rowPrice ν h a B T U e u c w n ≤ D^3 * (216 * unitPrice h a B D R C E) := by
  unfold Probe.rowPrice Probe.shortPrice
  refine weighted_sum (P := Grid.Included U w n)
    (f := fun i d => |Probe.physicalWeight U u h i d| *
      Probe.gapPrice (I ⊕ Fin 2) J a B c
        (Trim.variation (Probe.normal T h) (Probe.normal U h) e ν i d))
    hn ((dimension_le e).trans ht.dimension) (ht.nonneg E) ?_
  intro i hi d
  exact ht.near he hn i d ((Support.variation ν hs.normal (Probe.normal_trim he h) hw hd
    (fun j => (hb.signal j).measurable) (fun j t c => (hb.velocity j t c).measurable) hi d).trans hp)

theorem Uniform.root (ht : Uniform T u h a B c D R C)
    (hb : Probe.Bounds ν h a B T) (hs : Support.Inside T b h)
    {e : J ↪ I ⊕ Fin 2} (he : Trim T U e (100*w)) (hw : 0 < w) (hd : 8*h ≤ w)
    (hp : localTV T U ν b h w ≤ E) :
    Probe.rootPrice ν h a B T U e u c w ≤ sumPrice h a B D R C E := by
  have h₂ := ht.row hb hs he hw hd hp (by decide : 2 ≤ 3)
  have h₃ := ht.row hb hs he hw hd hp (le_refl 3)
  exact (add_le_add h₂ h₃).trans_eq (two_mul _).symm

end

section

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh
open Mesh.Root (Nets)


variable {N : Nets} {b : Bool} {w : Nets.Sample} {n k : ℕ}
    {h L d : ℝ} {x y : Point 2}

def span (d : ℝ) : ℝ := 1 + 100 * (d+4)

def count (k : ℕ) (d : ℝ) : ℝ := Grid.Net.capacity k * (d+4)^3 + 4

theorem span_ge (hd : 0 < d) : d ≤ span d := by
  unfold span
  linarith

theorem span_one (hd : 0 < d) : 1 ≤ span d :=
  le_add_of_nonneg_right (by positivity : 0 ≤ 100*(d+4))

theorem count_pos (k : ℕ) (hd : 0 < d) : 0 < count k d := by
  have hm := Grid.Net.capacity_pos k
  unfold count
  positivity

theorem extent_one (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) : 1 ≤ (d+4)/h :=
  (one_le_div hh).mpr (by linarith)

theorem dimension (hk : 4 ≤ (k:ℝ)) (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) :
    Grid.dimension (Grid.Net.Index k ((d+4)/h) ⊕ Fin 2) ≤ count k d * h⁻¹ ^ 3 := by
  let I := Grid.Net.Index k ((d+4)/h)
  have he : Grid.dimension (I ⊕ Fin 2) = Grid.dimension I + 4 := by
    simp only [Grid.dimension, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hi := Grid.Net.channels (by linarith : 1 ≤ (k:ℝ)) (extent_one hh hs hd)
  have hf : 4 ≤ 4 * h⁻¹ ^ 3 :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ((one_le_inv₀ hh).mpr hs))
  exact he.trans_le ((add_le_add hi hf).trans_eq (by unfold count; rw [div_eq_mul_inv]; ring))

theorem position_le (hw : Root.phaseIn b w) (hn : 0 < n)
    (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) (hℓ : N.length b = n*h)
    (i : Grid.Net.Index N.k ((d+4)/h)) :
    ‖(mesh n).val • N.point w (b,i.val)‖ ≤ span d := by
  have he := Root.point_difference N b w 0 i.val
  rw [sub_zero] at he
  have hx := (Grid.Net.radial (by linarith [N.hk] : 1 ≤ (N.k:ℝ))
    (extent_one hh hs hd) i.val w.1).mp i.property
  have hu := norm_le_norm_sub_add (N.point w (b,i.val)) (N.point w (b,0))
  rw [he, norm_smul, Real.norm_of_nonneg (N.length_pos b).le] at hu
  have hv := hu.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((Collision.norm_le_radius _).trans hx) (N.length_pos b).le)
    (hw.zero N))
  rw [norm_smul, Real.norm_of_nonneg (mesh n).property.le]
  refine (mul_le_mul_of_nonneg_left hv (mesh n).property.le).trans ?_
  rw [mul_add, ← mul_assoc, Root.length_physical hn hℓ, mul_left_comm h,
    mul_div_cancel₀ _ hh.ne']
  unfold span
  linarith

theorem marked_pos (hw : Root.phaseIn b w) (hn : 0 < n)
    (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) (hℓ : N.length b = n*h)
    (hx : ‖x‖ ≤ d) (hy : ‖y‖ ≤ d)
    (W : Grid.Window) (ν : Grid.Law) (z : Spacing → Spacing) (c : ℝ)
    (i : Grid.Net.Index N.k ((d+4)/h) ⊕ Fin 2) :
    ‖(Root.markedTable N b w W ν z n h ((d+4)/h) c x y).pos i‖ ≤ span d := by
  rcases i with i|j
  · exact position_le hw hn hh hs hd hℓ i
  · fin_cases j
    · exact hx.trans (span_ge hd)
    · exact hy.trans (span_ge hd)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
