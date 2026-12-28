module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridColumn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor

/-! The two angular replicas use the same compact windows. Away from
their pairwise diagonals, disjointness of the windows supplies all
separations for the single-bond limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Heat Heat.Quadrature Set
open Heat.Diagonal (Positions gap)
open QFTInfra.Foundation (Point)

variable {m : ℕ} {K : Fin m → Set (Point 2)} {v : Point 2} {d : Kernel.Position}

def attach {α : Type} (d : α × α) (x : Fin m → α) : Fin (m+2) → α :=
  Fin.cons d.1 (Fin.cons d.2 x)

def both (z : Positions (Fin m)) : Position (m+m) := Fin.append (first z) (second z)

structure Frame (K : Fin m → Set (Point 2)) (d : Kernel.Position) (v : Point 2) : Prop where
  compact : ∀ i, IsCompact (K i)
  disjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  off : ∀ i, K i ⊆ Sensor.off d
  avoids : ∀ i, v ∉ K i

variable {x : Position m} {z : Positions (Fin m)}

theorem attached (hd : d.1 ≠ d.2) (hv : v ∈ Sensor.off d)
    (hx : Function.Injective x) (ho : ∀ i, x i ∈ Sensor.off d ∧ v ≠ x i) :
    Function.Injective (attach d x) ∧ ∀ i, v ≠ attach d x i := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,Fin.cons_injective_iff.mpr ⟨?_,hx⟩⟩,?_⟩
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact hd hi.symm
    | succ j => exact (ho j).1.1 hi
  · rintro ⟨i,hi⟩
    exact (ho i).1.2 hi
  intro i
  cases i using Fin.cases with
  | zero => exact hv.1
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hv.2
    | succ k => exact (ho k).2

theorem Frame.unique (h : Frame K d v) (hx : x ∈ support K) : Function.Injective x := by
  intro i j hij
  by_contra hn
  exact Set.disjoint_left.mp (h.disjoint i j hn) (hx i) (hij.symm ▸ hx j)

theorem Frame.each (h : Frame K d v) (hx : x ∈ support K) (i : Fin m) :
    x i ∈ Sensor.off d ∧ v ≠ x i :=
  ⟨h.off i (hx i),fun he => h.avoids i (he.symm ▸ hx i)⟩

theorem Frame.single (h : Frame K d v) (hd : d.1 ≠ d.2) (hv : v ∈ Sensor.off d)
    (hx : x ∈ support K) :
    Function.Injective (attach d x) ∧ ∀ i, v ≠ attach d x i :=
  attached hd hv (h.unique hx) (h.each hx)

theorem supported {w : Fin m → Point 2 → ℝ} (ho : ∀ i x, x ∉ K i → w i x = 0)
    (hw : product w x ≠ 0) : x ∈ support K := by
  intro i
  by_contra hi
  exact hw (Finset.prod_eq_zero (Finset.mem_univ i) (ho i _ hi))

theorem Frame.double (h : Frame K d v) (hd : d.1 ≠ d.2) (hv : v ∈ Sensor.off d)
    {w : Fin m → Point 2 → ℝ} (ho : ∀ i x, x ∉ K i → w i x = 0)
    (hw : Quadrature.weight w z ≠ 0) (hg : ∀ i, 0 < gap z i) :
    Function.Injective (attach d (both z)) ∧ ∀ i, v ≠ attach d (both z) i := by
  have h₁ := supported ho (left_ne_zero_of_mul hw)
  have h₂ := supported ho (right_ne_zero_of_mul hw)
  refine attached hd hv (Fin.append_injective_iff.mpr ⟨h.unique h₁,h.unique h₂,?_⟩) ?_
  · intro i j hij
    by_cases e : i = j
    · subst j
      exact (sub_ne_zero.mp (norm_pos_iff.mp (hg i))) hij
    exact Set.disjoint_left.mp (h.disjoint i j e) (h₁ i) (hij.symm ▸ h₂ j)
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [both,Fin.append_left] using h.each h₁ j
  · simpa only [both,Fin.append_right] using h.each h₂ j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
