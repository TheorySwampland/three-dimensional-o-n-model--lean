module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Width

/-! Coordinates on the finite free column. The row map preserves the
product measure. Every internal time bond occurs exactly once, and a
field confined to one row is a constant field on its section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column

open StatisticalMechanics NonGaussian MeasureTheory
open PhaseDiagram.Pressure (box_mem_iff)
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open LeeYang (projection prior)
open FixedCenter.Large.Cylinder (integral_curry integral_reindex)

variable {B Ω : Finset Site} {t : ℤ} {n : ℕ}

theorem standard_column (R : ℕ) :
    standardCylinder R = Prism.column 0 (base R) (-(R : ℤ)) (2 * R) := by
  ext x
  rw [Prism.mem_column_iff (Prism.face_flat 0 (4 * R)), standardCylinder, Finset.mem_filter,
    box_mem_iff, abs_le, LayerChain.face, Finset.mem_filter, box_mem_iff]
  constructor
  · rintro ⟨hx, hl, hu⟩
    refine ⟨hl, by omega, fun i => ?_, by simp⟩
    by_cases hi : i = 0
    · simp [hi]
    simpa only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero] using hx i
  · rintro ⟨hl, hu, hx, _⟩
    refine ⟨fun i => ?_, by omega⟩
    by_cases hi : i = 0
    · subst i
      omega
    simpa only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero] using hx i

variable (hb : ∀ x ∈ B, x 0 = 0) (hΩ : Ω = Prism.column 0 B t n)

def place (t : ℤ) (j : ℕ) (x : Site) : Site := x + Pi.single 0 (t + j)

theorem place_step (t : ℤ) (j : ℕ) (x : Site) :
    place t j x + Pi.single 0 1 = place t (j + 1) x := by
  rw [place, place, Nat.cast_succ, ← add_assoc t, add_assoc, ← Pi.single_add]

include hΩ in
theorem place_mem (j : Fin (n + 1)) (x : ↥B) : place t j x.val ∈ Ω := by
  rw [hΩ]
  refine Prism.mem_column.mpr ⟨j, Nat.le_of_lt_succ j.isLt, ?_⟩
  rw [Prism.mem_level, place, add_sub_cancel_right]
  exact x.property

include hb in
theorem place_time (t : ℤ) (j : ℕ) (x : ↥B) : place t j x.val 0 = t + j := by
  rw [place, Pi.add_apply, Pi.single_eq_same, hb _ x.property, zero_add]

include hb hΩ in
theorem bijective :
    Function.Bijective (fun p : Fin (n + 1) × ↥B =>
      (⟨place t p.1 p.2.val, place_mem hΩ p.1 p.2⟩ : ↥Ω)) := by
  constructor
  · rintro ⟨j,x⟩ ⟨l,y⟩ he
    have he' : place t j x.val = place t l y.val := congrArg Subtype.val he
    have ht := congrFun he' 0
    rw [place_time hb, place_time hb] at ht
    have hj : j = l := Fin.ext (by omega)
    subst l
    exact Prod.ext rfl (Subtype.ext (add_right_cancel he'))
  · rintro ⟨z,hz⟩
    rw [hΩ, Prism.mem_column] at hz
    obtain ⟨j, hj, hx⟩ := hz
    rw [Prism.mem_level] at hx
    refine ⟨(⟨j, Nat.lt_succ_of_le hj⟩, ⟨_, hx⟩), Subtype.ext ?_⟩
    exact sub_add_cancel _ _

def chart (hb : ∀ x ∈ B, x 0 = 0) (hΩ : Ω = Prism.column 0 B t n) :
    Fin (n + 1) × ↥B ≃ ↥Ω :=
  Equiv.ofBijective _ (bijective hb hΩ)

def rows (hb : ∀ x ∈ B, x 0 = 0) (hΩ : Ω = Prism.column 0 B t n)
    (η : Pattern 2 Ω) : Fin (n + 1) → Pattern 2 B :=
  Function.curry (η ∘ chart hb hΩ)

theorem integral_rows (F : (Fin (n + 1) → Pattern 2 B) → ℂ) :
    (∫ η, F (rows hb hΩ η) ∂prior ↥Ω 2) =
      ∫ s, F s ∂Measure.pi fun _ : Fin (n + 1) => prior ↥B 2 :=
  (integral_reindex (chart hb hΩ) fun σ => F (Function.curry σ)).trans (integral_curry F)

theorem chart_time (p : Fin (n + 1) × ↥B) :
    (chart hb hΩ p).val 0 = t + (p.1 : ℕ) := place_time hb _ _ _

theorem projection_row (η : Pattern 2 Ω) (j : Fin (n + 1)) (i : Fin (2 : ℕ+)) :
    projection (face Ω (t + j)) i η =
      projection (fun _ => betaChi) i (rows hb hΩ η j) := by
  rw [projection, ← (chart hb hΩ).sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
  · intro l _ h
    refine Finset.sum_eq_zero fun x _ => ?_
    have hn : t + (l : ℕ) ≠ t + (j : ℕ) := by omega
    simp [face, chart_time, hn]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [face, chart_time, ite_eq_left rfl]
    rfl

def timeEdge (hb : ∀ x ∈ B, x 0 = 0) (hΩ : Ω = Prism.column 0 B t n)
    (p : Fin n × ↥B) : ↥(internalBonds Ω) :=
  ⟨((chart hb hΩ (p.1.castSucc, p.2)).val, 0), mem_internal.mpr
    ⟨(chart hb hΩ _).property, by
      change place t p.1 p.2.val + Pi.single 0 1 ∈ Ω
      rw [place_step]
      exact place_mem hΩ p.1.succ p.2⟩⟩

theorem timeEdge_source (p : Fin n × ↥B) :
    (graph Ω).left (timeEdge hb hΩ p) = chart hb hΩ (p.1.castSucc, p.2) := rfl

theorem timeEdge_target (p : Fin n × ↥B) :
    (graph Ω).right (timeEdge hb hΩ p) = chart hb hΩ (p.1.succ, p.2) :=
  Subtype.ext (place_step _ _ _)

theorem timeEdge_injective : Function.Injective (timeEdge hb hΩ) := by
  intro p q he
  have h := congrArg (graph Ω).left he
  rw [timeEdge_source, timeEdge_source] at h
  obtain ⟨hl, hr⟩ := Prod.mk.inj ((chart hb hΩ).injective h)
  exact Prod.ext (Fin.ext (congrArg (fun i : Fin (n+1) => i.val) hl)) hr

theorem timeEdge_range (e : ↥(internalBonds Ω)) (he : e.val.2 = 0) :
    e ∈ Set.range (timeEdge hb hΩ) := by
  obtain ⟨⟨k,x⟩, hx⟩ := (chart hb hΩ).surjective ((graph Ω).left e)
  have ht : e.val.1 0 = t + (k : ℕ) := by
    rw [← show (chart hb hΩ (k,x)).val = e.val.1 from congrArg Subtype.val hx]
    exact chart_time hb hΩ _
  have hy : target e.val ∈ Prism.column 0 B t n :=
    (congrArg (fun D => target e.val ∈ D) hΩ).mp (mem_internal.mp e.property).2
  rw [Prism.mem_column_iff hb] at hy
  have hu := hy.2.1
  rw [target, Pi.add_apply, he, Pi.single_eq_same] at hu
  refine ⟨(⟨k.val, by omega⟩, x), Subtype.ext (Prod.ext ?_ he.symm)⟩
  exact congrArg Subtype.val hx

theorem sum_time {F : ↥(internalBonds Ω) → ℝ} (hf : ∀ e, e.val.2 ≠ 0 → F e = 0) :
    ∑ e, F e = ∑ j : Fin n, ∑ x : ↥B, F (timeEdge hb hΩ (j, x)) := by
  rw [← Fintype.sum_prod_type' (fun j x => F (timeEdge hb hΩ (j, x)))]
  exact (Fintype.sum_of_injective (timeEdge hb hΩ) (timeEdge_injective hb hΩ) _ _
    (fun e he => hf e (mt (timeEdge_range hb hΩ e) he)) (fun _ => rfl)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column
end
