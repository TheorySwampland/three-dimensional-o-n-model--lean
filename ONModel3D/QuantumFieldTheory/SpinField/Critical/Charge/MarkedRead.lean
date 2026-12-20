module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PartialWire
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Monomial

/-! Leave one marked label out of the contraction. Its local readout
is fixed by the set of surviving site variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

variable {ι κ V α : Type} [DecidableEq ι] [DecidableEq κ] {D : Incidence V α ι}

namespace Layout

variable (L : Layout D κ) (o : κ) (S : Finset ι)

def markedRead (k : κ) (s : Finset ι) :=
  D.localRead L.label k (if k = o then L.mask o \ S else s)

def mark (s : Finset ι) := (s \ L.mask o) ∪ (L.mask o \ S)

theorem markedRead_eq (k : κ) (s : Finset ι) :
    L.markedRead o S k (s ∩ L.mask k) =
      D.localRead L.label k (L.mark o S s ∩ L.mask k) := by
  unfold markedRead
  congr 1
  by_cases h : k = o
  · subst k
    ext i
    by_cases hi : i ∈ L.mask o <;> simp [mark,hi]
  · ext i
    by_cases hi : i ∈ L.mask k
    · have hn := Finset.disjoint_left.mp (L.disjoint k o h) hi
      simp [mark,h,hi,hn]
    · simp [hi,h]

omit [DecidableEq κ] in
theorem mark_complement (hs : S ⊆ D.wires ∩ L.mask o) (s : Finset ι) :
    D.wires \ L.mark o S s = ((D.wires \ L.mask o) \ s) ∪ S := by
  ext i
  by_cases hi : i ∈ S
  · obtain ⟨hw,hm⟩ := Finset.mem_inter.mp (hs hi)
    simp [mark,hi,hw,hm]
  · by_cases hm : i ∈ L.mask o <;> simp [mark,hm,hi]

theorem marked_factor {k : κ} (hk : k ≠ o) (g : Poly ι) (ω : V → Rotor) :
    factor (D.wires \ L.mask o) (L.mask k) g 0 (L.markedRead o S k) ω =
      factor D.wires (L.mask k) g 0 (D.localRead L.label k) ω := by
  unfold factor
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := (L.disjoint k o hk).mono_left (Finset.mem_powerset.mp hs)
  have he : s \ (D.wires \ L.mask o) = s \ D.wires := by
    ext i
    by_cases hi : i ∈ s
    · simp [hi,Finset.disjoint_left.mp hd hi]
    · simp [hi]
  simp only [he,markedRead,hk,ite_false]

theorem marked_self (ω : V → Rotor) :
    factor (D.wires \ L.mask o) (L.mask o) (monomial ∅ 1) 0 (L.markedRead o S o) ω =
      D.localRead L.label o (L.mask o \ S) ω := by
  rw [factor_monomial (Finset.empty_subset _)]
  simp [markedRead]

variable [Fintype V] [DecidableEq V] [Fintype κ] [Fintype ι]

def markedPoly (w : V → Profile) (g : κ → Poly ι) : Poly ι :=
  partialWire D.copy D.wires (D.wires \ L.mask o) (D.siteFactor w) (blocks L.mask g Finset.univ)

omit [DecidableEq κ] in
theorem marked_hess (w : V → Profile) {g : κ → Poly ι} {d : κ → ℕ}
    (hg : ∀ k, Regular (d k) (g k)) (ht : ∀ k, Supported (L.mask k) (g k))
    (he : D.occurrence.card + ∑ k, d k = (D.wires \ L.mask o).card + 2) :
    OnePositive (hess (L.markedPoly o w g)) ∧ 0 ≤ L.markedPoly o w g :=
  partialWire_hess L.disjoint_copies (D.site_regular w) (regular_blocks L.disjoint ht hg _)
    (D.site_supported w) (supported_blocks _ _ _) he

theorem integral_marked (w : V → Profile) (g : κ → Poly ι) (hs : S ⊆ D.wires ∩ L.mask o) :
    (∫ ω, ∏ k, factor (D.wires \ L.mask o) (L.mask k) (g k) 0 (L.markedRead o S k) ω
      ∂productLaw w) = L.markedPoly o w g (S.map D.copy) := by
  refine integral_partialWire Finset.sdiff_subset L.wires_subset L.disjoint_copies
    (hs.trans Finset.inter_subset_left)
    (Finset.disjoint_sdiff.mono_left (hs.trans Finset.inter_subset_right)) L.disjoint g
    _ _ ?_ ?_
  · intro s _
    simp_rw [L.markedRead_eq]
    exact D.read_integrable w L.label L.mask (L.mark o S s)
  · intro s _
    simp_rw [L.markedRead_eq]
    rw [L.integral_read,L.mark_complement o S hs,Finset.map_union]

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
