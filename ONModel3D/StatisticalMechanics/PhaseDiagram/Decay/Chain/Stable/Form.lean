module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Generate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Polynomial

/-! The generating polynomial of the labels close to the points of a word is the mean of first
order factors, items 8 and 9 of decay-vanish.md, section four. So one more label divided by the
polynomial lies in the closed right half plane, for coefficients in the closed right half plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L : ℕ}
  {T : List Cell} {S : List (ℂ × Cell)} {q : ℝ × ℕ} {c : Space} {n : ℕ} {t : Bool}

/-- The contents without windows. -/
def Kind.Pure : Kind → Prop
  | .residue _ _ => False
  | _ => True

/-- The labels of a cell as factors. -/
def Cell.labels (q : ℝ × ℕ) (x : Cell) : List (ℝ × ℂ × Bool × Site) :=
  match x.kind with
  | .double t => [(0,1,t,corner q.2 (x.point q.1)),(0,1,t,corner q.2 (x.point q.1))]
  | .single t => [(0,1,t,corner q.2 (x.point q.1))]
  | .residue _ _ => []

/-- The inverse unit of a cell. -/
def Cell.scale {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (q : ℝ × ℕ)
    (x : Cell) : ℝ :=
  match x.kind with
  | .single _ => (Real.sqrt (axial i j ν q.2))⁻¹
  | _ => (double i j ν q.2)⁻¹

/-- The weight of a cell with its unit. -/
def Cell.unit {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (q : ℝ × ℕ)
    (x : Cell) : ℝ := x.cost q.1 * x.scale i j ν q

/-- The factor `1 + a z` of a label close to a base point. -/
def slot {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (q : ℝ × ℕ)
    (p : ℂ × Cell) : ℝ × ℂ × Bool × Site :=
  (1,p.1 * p.2.unit i j ν q,(match p.2.kind with | .single t => t | _ => true),
    corner q.2 (p.2.point q.1))

/-- The product of the weights with their units. -/
def units {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (q : ℝ × ℕ)
    (T : List Cell) : ℝ := (T.map fun x => x.unit i j ν q).prod

theorem unit_nonneg (hq : 0 < q.1) (x : Cell) : 0 ≤ x.unit i j ν q := by
  refine mul_nonneg (cost_pos x hq).le ?_
  unfold Cell.scale
  split
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem factors_cons {X : Type*} (p : ℝ × ℂ × Bool × X) (K : List (ℝ × ℂ × Bool × X))
    (σ : X → Spin N) : factors i j (p :: K) σ =
      ((p.1:ℂ) + p.2.1 * signed p.2.2.1 (coord i j (σ p.2.2.2))) * factors i j K σ := by
  simp [factors]

theorem factors_append {X : Type*} (K K' : List (ℝ × ℂ × Bool × X)) (σ : X → Spin N) :
    factors i j (K ++ K') σ = factors i j K σ * factors i j K' σ := by
  simp [factors]

theorem factors_single (q : ℝ × ℕ) (c : Space) (n : ℕ) (t : Bool) (σ : SpinConfiguration N) :
    factors i j (Cell.labels q ⟨c,n,.single t⟩) σ =
      signed t (coord i j (σ (corner q.2 ((⟨c,n,.single t⟩ : Cell).point q.1)))) := by
  simp [factors,Cell.labels]

theorem factors_double (q : ℝ × ℕ) (c : Space) (n : ℕ) (t : Bool) (σ : SpinConfiguration N) :
    factors i j (Cell.labels q ⟨c,n,.double t⟩) σ =
      signed t (coord i j (σ (corner q.2 ((⟨c,n,.single t⟩ : Cell).point q.1)))) *
        signed t (coord i j (σ (corner q.2 ((⟨c,n,.single t⟩ : Cell).point q.1)))) := by
  simp [factors,Cell.labels,Cell.point]

theorem units_nonneg (hq : 0 < q.1) (T : List Cell) : 0 ≤ units i j ν q T :=
  List.prod_nonneg fun a ha => by
    obtain ⟨y,-,rfl⟩ := List.mem_map.mp ha
    exact unit_nonneg hq y

theorem units_cons (x : Cell) (T : List Cell) :
    units i j ν q (x :: T) = x.unit i j ν q * units i j ν q T := by simp [units]

/-- The value of a word without windows. -/
theorem value_pure (hT : ∀ x ∈ T, x.kind.Pure) (ε : ℝ) (σ : SpinConfiguration N) :
    value i j ν q.2 ((spell L ε (place T q.1)).map (Piece.atom q.2)) σ =
      (((T.map fun x => x.scale i j ν q).prod : ℝ) : ℂ) *
        factors i j (T.flatMap (Cell.labels q)) σ := by
  induction T with
  | nil => simp [spell,place,value,factors]
  | cons x T ih =>
    have h1 := ih fun y hy => hT y (List.mem_cons_of_mem _ hy)
    have h2 := hT x List.mem_cons_self
    obtain ⟨c,m,κ⟩ := x
    rw [place,List.map_cons,spell_cons,List.map_append,value,List.map_append,List.prod_append]
    change _ * value i j ν q.2 ((spell L ε (place T q.1)).map (Piece.atom q.2)) σ = _
    rw [h1,List.flatMap_cons,factors_append,List.map_cons,List.prod_cons,
      Complex.ofReal_mul]
    have hs (t : Bool) (z : ℂ) : signed t (z ^ 2) = signed t z * signed t z := by
      cases t <;> simp [signed,sq]
    cases κ with
    | double t =>
      simp only [Kind.pieces,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Piece.atom,
        Atom.value,Cell.scale,factors_double,hs,Complex.ofReal_inv]
      simp only [Cell.point]
      ring
    | single t =>
      simp only [Kind.pieces,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Piece.atom,
        Atom.value,Cell.scale,factors_single,Complex.ofReal_inv]
      rw [Finsupp.sum_single_index (by simp)]
      simp only [Complex.ofReal_one,one_mul]
      ring
    | residue s t => exact h2.elim

/-- The generating polynomial as the mean of first order factors. -/
theorem gen_factors (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hT : ∀ x ∈ T, x.kind.Pure)
    (hS : ∀ p ∈ S, ∃ t, p.2.kind = .single t) :
    gen i j ν L S T q = (units i j ν q T : ℂ) *
      ∫ σ, factors i j (S.map (slot i j ν q) ++ T.flatMap (Cell.labels q)) σ ∂ν.toMeasure := by
  induction S generalizing T with
  | nil =>
    rw [gen,reading,read,Complex.ofReal_mul,← integral_value h hij]
    simp only [value_pure hT,List.map_nil,List.nil_append,integral_const_mul,units,Cell.unit,price,
      List.prod_map_mul,Complex.ofReal_mul,mul_assoc]
  | cons p S ih =>
    obtain ⟨t,ht⟩ := hS p List.mem_cons_self
    have hS' : ∀ p ∈ S, ∃ t, p.2.kind = .single t := fun p hp => hS p (List.mem_cons_of_mem _ hp)
    rw [gen,ih hT hS',ih (T := p.2 :: T) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ht]
        trivial
      · exact hT x hx) hS']
    have hi (K : List (ℝ × ℂ × Bool × Site)) : Integrable (factors i j K) ν.toMeasure :=
      (continuous_factors i j K).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1 (σ : SpinConfiguration N) :
        factors i j ((p :: S).map (slot i j ν q) ++ T.flatMap (Cell.labels q)) σ =
          factors i j (S.map (slot i j ν q) ++ T.flatMap (Cell.labels q)) σ +
            (p.1 * p.2.unit i j ν q) *
              factors i j (S.map (slot i j ν q) ++ (p.2 :: T).flatMap (Cell.labels q)) σ := by
      rw [List.map_cons,List.cons_append,factors_cons,List.flatMap_cons,factors_append,
        factors_append,factors_append]
      obtain ⟨a,c,m,κ⟩ := p
      obtain rfl : κ = .single t := ht
      simp only [slot,factors_single,Complex.ofReal_one]
      ring
    simp only [h1]
    rw [integral_add (hi _) ((hi _).const_mul _),integral_const_mul,units_cons,Complex.ofReal_mul]
    ring

theorem slot_nonneg (hq : 0 < q.1) (hS : ∀ p ∈ S, 0 ≤ p.1.re) :
    ∀ p ∈ S.map (slot i j ν q) ++ T.flatMap (Cell.labels q), 0 ≤ p.1 ∧ 0 ≤ p.2.1.re := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    refine ⟨zero_le_one,?_⟩
    simp only [slot,Complex.re_mul_ofReal]
    exact mul_nonneg (hS r hr) (unit_nonneg hq _)
  · obtain ⟨⟨c,m,κ⟩,-,hx⟩ := List.mem_flatMap.mp hp
    cases κ <;> simp only [Cell.labels,List.mem_cons,List.not_mem_nil,or_false,or_self] at hx <;>
      subst hx <;> simp

/-- One more label against the generating polynomial. -/
theorem gen_label (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hq : 0 < q.1)
    (hT : ∀ x ∈ T, x.kind.Pure) (hS : ∀ p ∈ S, (∃ t, p.2.kind = .single t) ∧ 0 ≤ p.1.re) :
    0 ≤ (gen i j ν L S (⟨c,n,.single t⟩ :: T) q * conj (gen i j ν L S T q)).re := by
  let x : Cell := ⟨c,n,.single t⟩
  let K := S.map (slot i j ν q) ++ T.flatMap (Cell.labels q)
  have h1 := factors_state h hij (K := K) (slot_nonneg hq fun p hp => (hS p hp).2) t
    (corner q.2 (x.point q.1))
  have hx : ∀ y ∈ x :: T, y.kind.Pure := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · trivial
    · exact hT y hy
  rw [gen_factors h hij hT fun p hp => (hS p hp).1,gen_factors h hij hx fun p hp => (hS p hp).1]
  have h2 (σ : SpinConfiguration N) :
      factors i j (S.map (slot i j ν q) ++ (x :: T).flatMap (Cell.labels q)) σ =
        factors i j K σ * signed t (coord i j (σ (corner q.2 (x.point q.1)))) := by
    simp only [K,List.flatMap_cons,factors_append,x,factors_single]
    ring
  simp only [h2]
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  exact mul_nonneg (mul_nonneg (units_nonneg hq _) (units_nonneg hq _)) h1

/-- A double label against an ordinary label at the same point. -/
theorem gen_double (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hq : 0 < q.1)
    (hT : ∀ x ∈ T, x.kind.Pure) (hS : ∀ p ∈ S, (∃ t, p.2.kind = .single t) ∧ 0 ≤ p.1.re) :
    0 ≤ (gen i j ν L S (⟨c,n,.double t⟩ :: T) q *
      conj (gen i j ν L S (⟨c,n,.single t⟩ :: T) q)).re := by
  let x : Cell := ⟨c,n,.single t⟩
  let y : Cell := ⟨c,n,.double t⟩
  let K := S.map (slot i j ν q) ++ (x :: T).flatMap (Cell.labels q)
  have h1 := factors_state h hij (K := K) (slot_nonneg hq fun p hp => (hS p hp).2) t
    (corner q.2 (x.point q.1))
  have hp (z : Cell) (hz : z.kind.Pure) : ∀ y ∈ z :: T, y.kind.Pure := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz
    · exact hT y hy
  rw [gen_factors h hij (hp x trivial) fun p hp => (hS p hp).1,
    gen_factors h hij (hp y trivial) fun p hp => (hS p hp).1]
  have h2 (σ : SpinConfiguration N) :
      factors i j (S.map (slot i j ν q) ++ (y :: T).flatMap (Cell.labels q)) σ =
        factors i j K σ * signed t (coord i j (σ (corner q.2 (x.point q.1)))) := by
    simp only [K,List.flatMap_cons,factors_append,x,y,factors_single,factors_double]
    ring
  simp only [h2]
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  exact mul_nonneg (mul_nonneg (units_nonneg hq _) (units_nonneg hq _)) h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
