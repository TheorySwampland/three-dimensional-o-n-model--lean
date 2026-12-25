module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result

/-! Words of labels at sites as tables, and the expansion of a word of windows over the
sites which are read, tensor/apply.md. The bound of `Growth.table_separated` becomes one
factor for every label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (table labels doubled envelope)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R n : ℕ} {ρ : ℝ}

/-- One label at a site, `double` or ordinary. -/
structure Mark where
  double : Bool
  sign : Bool
  site : Site

/-- The unit of a label at the radius `R`. -/
def unit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (b : Bool) : ℝ :=
  if b then double i j ν R else √(axial i j ν R)

/-- The number read at the site. -/
def Mark.value (i j : Fin N) (m : Mark) (σ : SpinConfiguration N) : ℂ :=
  signed m.sign (if m.double then coord i j (σ m.site) ^ 2 else coord i j (σ m.site))

/-- The factor of one label with separation `d` in the bound of a table. -/
def toll (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ : ℝ) (b : Bool) (d : ℕ) : ℝ :=
  if b then envelope i j ν ρ d else √(axial i j ν (d / 4))

private theorem prod_signed {I : Type} [Fintype I] (s : I → Bool) (z : I → ℂ) :
    ∏ k, signed (s k) (z k) = (∏ k with s k = true, z k) * ∏ k with ¬ s k = true, conj (z k) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => s k = true)]
  congr 1 <;> refine Finset.prod_congr rfl fun k hk => ?_
  · rw [signed,ite_eq_left (Finset.mem_filter.mp hk).2]
  · rw [signed,ite_eq_right (Finset.mem_filter.mp hk).2]

/-- A word of labels at sites is a table. -/
theorem prod_mark (m : Fin n → Mark) (σ : SpinConfiguration N) :
    ∏ k, (m k).value i j σ =
      labels i j
        (doubled (fun k : {k // (m k).double = true} => (m k).site)
          (fun k : {k // ¬ (m k).double = true} => (m k).site)
          (Finset.univ.filter fun k => (m k).sign = true) (Finset.univ.filter fun k => (m k).sign = true))
        (doubled (fun k : {k // (m k).double = true} => (m k).site)
          (fun k : {k // ¬ (m k).double = true} => (m k).site)
          (Finset.univ.filter fun k => ¬ (m k).sign = true)
          (Finset.univ.filter fun k => ¬ (m k).sign = true)) σ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => (m k).double = true)]
  have h1 (k : {k // (m k).double = true}) : (m k).value i j σ =
      signed (m k).sign (coord i j (σ (m k).site) ^ 2) := by rw [Mark.value,ite_eq_left k.2]
  have h2 (k : {k // ¬ (m k).double = true}) : (m k).value i j σ =
      signed (m k).sign (coord i j (σ (m k).site)) := by rw [Mark.value,ite_eq_right k.2]
  rw [Finset.prod_congr rfl fun k _ => h1 k,Finset.prod_congr rfl fun k _ => h2 k,
    prod_signed (fun k : {k // (m k).double = true} => (m k).sign),
    prod_signed (fun k : {k // ¬ (m k).double = true} => (m k).sign)]
  simp only [labels,doubled,Multiset.map_add,Multiset.prod_add,Multiset.map_map,Function.comp_def,
    Finset.prod_map_val,map_pow,Finset.prod_pow]
  ring

/-- One factor for every label of a word at sites. The separation is at most the distance to
every other label, and labels at one site have the separation one. -/
theorem mark_near (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Fin n → Mark) (d : Fin n → ℕ), (∀ k, 1 ≤ d k) →
      (∀ k l, k ≠ l → d k ≤ max 1 (radius ((m k).site - (m l).site))) →
        |(∫ σ, ∏ k, (m k).value i j σ ∂ν.toMeasure).re| ≤ C * ∏ k, toll i j ν ρ (m k).double (d k) := by
  obtain ⟨C,hC,h1⟩ := Growth.table_separated h hij hρ n
  refine ⟨C,hC,fun m d hd h2 => ?_⟩
  have h4 := h1 (fun k : {k // (m k).double = true} => (m k).site)
    (fun k : {k // ¬ (m k).double = true} => (m k).site) (fun k => d k) (fun k => d k)
    (fun k => hd k) (fun k l hkl => h2 k l fun h => hkl (Subtype.ext h))
    (fun k o => by rw [Growth.radius_comm]; exact h2 k o fun h => o.2 (h ▸ k.2))
    (fun o k => h2 o k fun h => o.2 (h ▸ k.2))
    (fun k l hkl => h2 k l fun h => hkl (Subtype.ext h))
    (Finset.univ.filter fun k => (m k).sign = true) (Finset.univ.filter fun k => ¬ (m k).sign = true)
    (Finset.univ.filter fun k => (m k).sign = true) (Finset.univ.filter fun k => ¬ (m k).sign = true)
    (Finset.disjoint_filter_filter_not _ _ _) (Finset.disjoint_filter_filter_not _ _ _) (by
      rw [Finset.card_filter_add_card_filter_not,add_assoc,Finset.card_filter_add_card_filter_not]
      rw [Finset.card_univ,Finset.card_univ,Fintype.card_subtype_compl,
        Nat.add_sub_cancel' (Fintype.card_subtype_le _),Fintype.card_fin])
  simp only [prod_mark]
  change |table i j ν _ _| ≤ _
  rw [abs_of_nonneg (Growth.Chain.table_nonneg hij h _ _)]
  refine h4.trans_eq ?_
  rw [Finset.filter_union_filter_not_eq,Finset.filter_union_filter_not_eq,mul_assoc,
    ← Fintype.prod_subtype_mul_prod_subtype (fun k => (m k).double = true)]
  congr 2 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · rw [toll,ite_eq_left k.2]
  · rw [toll,ite_eq_right k.2]

/-- The case of distinct sites. -/
theorem mark_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Fin n → Mark) (d : Fin n → ℕ), (∀ k, 1 ≤ d k) →
      (∀ k l, k ≠ l → (d k : ℝ) ≤ dist (m k).site (m l).site) →
        |(∫ σ, ∏ k, (m k).value i j σ ∂ν.toMeasure).re| ≤ C * ∏ k, toll i j ν ρ (m k).double (d k) := by
  obtain ⟨C,hC,h1⟩ := mark_near h hij hρ n
  refine ⟨C,hC,fun m d hd hs => h1 m d hd fun k l hkl => le_max_of_le_right ?_⟩
  have h3 := hs k l hkl
  rw [← QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_sub] at h3
  exact_mod_cast h3

/-- The kind, the sign and the coefficients of a label. -/
def Atom.isDouble : Atom → Bool
  | .pole _ _ => true
  | .wave _ _ => false

def Atom.sign : Atom → Bool
  | .pole s _ => s
  | .wave s _ => s

def Atom.coefficient : Atom → Site → ℝ
  | .pole _ _ => fun _ => 1
  | .wave _ w => w

theorem Atom.sum_coefficient (a : Atom) : ∑ x ∈ a.region, |a.coefficient x| = a.weight := by
  cases a with
  | pole s x => simp [Atom.region,Atom.coefficient,Atom.weight]
  | wave s w => rfl

theorem Atom.weight_nonneg (a : Atom) : 0 ≤ a.weight := by
  rw [← a.sum_coefficient]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Atom.value_eq (a : Atom) (σ : SpinConfiguration N) : a.value i j ν R σ =
    (∑ x ∈ a.region, (a.coefficient x : ℂ) * (Mark.mk a.isDouble a.sign x).value i j σ) /
      (unit i j ν R a.isDouble : ℂ) := by
  cases a with
  | pole s x => simp [Atom.value,Atom.region,Atom.coefficient,Atom.isDouble,Atom.sign,Mark.value,unit]
  | wave s w =>
    simp only [Atom.value,Atom.region,Atom.coefficient,Atom.isDouble,Atom.sign,Mark.value,unit,
      Bool.false_eq_true,ite_false]
    congr 1
    cases s
    · simp only [signed,Bool.false_eq_true,ite_false,Finsupp.sum,map_sum,map_mul,Complex.conj_ofReal]
    · simp only [signed,ite_true,Finsupp.sum]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
