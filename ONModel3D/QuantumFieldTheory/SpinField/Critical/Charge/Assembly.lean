module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Incidence

/-! Grouping the same finite occurrence set by site or by external
factor. Only the site grouping enters the product integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

variable {V α ι κ : Type}

abbrev productLaw [Fintype V] (w : V → Profile) : Measure (V → Rotor) :=
  Measure.pi fun v => rotorLaw (w v)

namespace Incidence

variable (D : Incidence V α ι) [DecidableEq ι]

def entry (s : Finset ι) (i : α) (z : Rotor) :=
  symbol (D.X i ∉ s) (D.Y i ∈ s) z

def localRead [DecidableEq κ] (label : α → κ) (k : κ) (s : Finset ι) (ω : V → Rotor) :=
  ∏ i ∈ D.occurrence with label i = k, D.entry s i (ω (D.vertex i))

theorem entry_continuous (s : Finset ι) (i : α) : Continuous (D.entry s i) :=
  continuous_symbol _ _

theorem continuous_read [DecidableEq κ] (label : α → κ) (k : κ) (s : Finset ι) :
    Continuous (D.localRead label k s) :=
  continuous_finsetProd _ fun i _ => (D.entry_continuous s i).comp (continuous_apply _)

variable [Fintype V]

theorem read_integrable [DecidableEq κ] [Fintype κ] (w : V → Profile)
    (label : α → κ) (U : κ → Finset ι) (s : Finset ι) :
    Integrable (fun ω => ∏ k, D.localRead label k (s ∩ U k) ω) (productLaw w) :=
  (continuous_finsetProd _ (fun k _ => D.continuous_read label k (s ∩ U k))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

variable [DecidableEq V]

theorem integral_entries (w : V → Profile) (s : Finset ι) :
    (∫ ω, ∏ i ∈ D.occurrence, D.entry s i (ω (D.vertex i)) ∂productLaw w) =
      D.siteFactor w ((D.wires \ s).map D.copy) := by
  have he (ω : V → Rotor) :
      (∏ i ∈ D.occurrence, D.entry s i (ω (D.vertex i))) =
      ∏ v, ∏ i ∈ D.localSlots v, D.entry s i (ω v) := by
    rw [← Finset.prod_fiberwise D.occurrence D.vertex]
    exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]
  have hu : (D.wires \ s).map D.copy ⊆ Finset.univ.biUnion D.localVars := by
    rw [D.union_localVars]
    exact Finset.map_subset_map.mpr Finset.sdiff_subset
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod
    (fun v z => ∏ i ∈ D.localSlots v, D.entry s i z),siteFactor,blocks,ite_eq_left hu,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact integral_symbol_complement (w v) (τ := D.copy) (X := D.X) (Y := D.Y)
    (E := D.localSlots v) (D.separate_copies v v)
    ((Finset.map_subset_map.mpr (D.local_subset v)).trans Finset.subset_union_left)
    ((Finset.map_subset_map.mpr (D.local_subset v)).trans Finset.subset_union_right) s

end Incidence

structure Layout (D : Incidence V α ι) (κ : Type) [DecidableEq ι] where
  label : α → κ
  mask : κ → Finset ι
  disjoint : ∀ i j, i ≠ j → Disjoint (mask i) (mask j)
  first : ∀ i ∈ D.occurrence, D.X i ∈ mask (label i)
  second : ∀ i ∈ D.occurrence, D.Y i ∈ mask (label i)
  free : ∀ k, Disjoint (mask k) (D.wires.map D.copy)

namespace Layout

variable {D : Incidence V α ι} [DecidableEq ι] (L : Layout D κ) [Fintype κ]

def outer : Finset ι := Finset.univ.biUnion L.mask

theorem wires_subset : D.wires ⊆ L.outer := by
  intro j hj
  rcases Finset.mem_union.mp hj with h|h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_biUnion.mpr ⟨L.label i,Finset.mem_univ _,L.first i hi⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_biUnion.mpr ⟨L.label i,Finset.mem_univ _,L.second i hi⟩

theorem disjoint_copies : Disjoint L.outer (D.wires.map D.copy) :=
  (Finset.disjoint_biUnion_left ..).mpr (fun k _ => L.free k)

variable [DecidableEq κ]

theorem prod_read (s : Finset ι) (ω : V → Rotor) :
    (∏ k, D.localRead L.label k (s ∩ L.mask k) ω) =
      ∏ i ∈ D.occurrence, D.entry s i (ω (D.vertex i)) := by
  rw [← Finset.prod_fiberwise D.occurrence L.label]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨hi',rfl⟩ := Finset.mem_filter.mp hi
  simp [Incidence.entry,L.first i hi',L.second i hi']

variable [DecidableEq V] [Fintype V]

theorem integral_read (w : V → Profile) (s : Finset ι) :
    (∫ ω, ∏ k, D.localRead L.label k (s ∩ L.mask k) ω ∂productLaw w) =
      D.siteFactor w ((D.wires \ s).map D.copy) := by
  simp_rw [L.prod_read]
  exact D.integral_entries w s

theorem ray [Fintype ι] (w : V → Profile) {e : κ → ℕ} {g : κ → Poly ι} {a r : ι → ℝ}
    (hg : ∀ k, Regular (e k) (g k)) (ht : ∀ k, Supported (L.mask k) (g k))
    (hk : D.occurrence.card ≤ ∑ k, e k) (hr0 : 0 ≤ r) (ha0 : 0 ≤ a)
    (hr : ∀ i ∉ L.outer \ D.wires, r i = 0) (ha : ∀ i ∉ L.outer \ D.wires, a i = 0) :
    RayBound (fun t : ℝ => (∫ ω, ∏ k, factor D.wires (L.mask k) (g k) (r + t • a)
      (D.localRead L.label k) ω ∂productLaw w).re) := by
  refine ray_integral L.disjoint L.wires_subset L.disjoint_copies (D.site_regular w) hg
    (D.site_supported w) ht ?_ hr0 ha0 hr ha
    (fun s _ => D.read_integrable w L.label L.mask s) (fun s _ => L.integral_read w s)
  rw [D.card_wires]
  omega

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
