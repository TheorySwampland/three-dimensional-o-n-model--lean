module

public import ONModel3D.StatisticalMechanics.CenterKernel.Bridge
public import ONModel3D.StatisticalMechanics.LayerBridge.Face

/-! The two physical comparisons of center-kernel/durable.md, lines 3–23.
For a one-sided comparison the lower end stays at −L. With both sides
the shorter inner interval is centered at the mirror plane 1/2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

open Prism LayerChain

inductive Mode where
  | one
  | both
  deriving DecidableEq

def slab (k : Fin 3) (L : ℕ) (a b : ℤ) : Finset Site :=
  if a ≤ b then column k (face k L) a (b-a).toNat else ∅

def foot (k : Fin 3) (x : Site) := x - Pi.single k (x k)

theorem mem_slab {k : Fin 3} {L : ℕ} {a b : ℤ} {x : Site} :
    x ∈ slab k L a b ↔ a ≤ x k ∧ x k ≤ b ∧ foot k x ∈ face k L := by
  unfold slab
  by_cases h : a ≤ b
  · rw [ite_eq_left h,mem_column_iff (face_flat _ _),
      show a + ((b-a).toNat:ℤ) = b by omega]
    rfl
  · rw [ite_eq_right h]
    exact iff_of_false (Finset.notMem_empty _) fun ⟨ha,hb,_⟩ => h (ha.trans hb)

def first (k : Fin 3) (L : ℕ) := slab k L (-L) L

def other (k : Fin 3) (L : ℕ) (m : Mode) : Finset Site :=
  slab k L (match m with | .one => -L | .both => 1-L) (L+1)

def lower (L : ℕ) (m : Mode) (j : ℕ) : ℤ :=
  match m with
  | .one => -L
  | .both => 1-j

def region (k : Fin 3) (L : ℕ) (m : Mode) (j : ℕ) :=
  slab k L (lower L m j) j

def skin (k : Fin 3) (L : ℕ) (m : Mode) (j : ℕ) :=
  region k L m j \ region k L m (j-1)

def strip (k : Fin 3) (L : ℕ) (m : Mode) (a b : ℕ) :=
  region k L m b \ region k L m (a-1)

theorem first_eq (k : Fin 3) (L : ℕ) : first k L = box L := by
  rw [first,slab,ite_eq_left (by omega),show ((L:ℤ) - -L).toNat = 2*L by omega]
  exact column_face k L

theorem region_mono (k : Fin 3) (L : ℕ) (m : Mode) : Monotone (region k L m) := by
  intro a b h x hx
  rw [region,mem_slab] at hx ⊢
  obtain ⟨h₁,h₂,h₃⟩ := hx
  refine ⟨?_,by omega,h₃⟩
  cases m <;> simp only [lower] at h₁ ⊢ <;> omega

theorem skin_subset (k : Fin 3) (L : ℕ) (m : Mode) (j : ℕ) :
    skin k L m j ⊆ region k L m j := Finset.sdiff_subset

theorem skin_sub_strip {k : Fin 3} {L a b j : ℕ} {m : Mode} (ha : a ≤ j) (hb : j ≤ b) :
    skin k L m j ⊆ strip k L m a b :=
  Finset.sdiff_subset_sdiff (region_mono _ _ _ hb) (region_mono _ _ _ (Nat.sub_le_sub_right ha _))

theorem strip_succ {k : Fin 3} {L a b : ℕ} {m : Mode} (h : a ≤ b+1) :
    strip k L m a (b+1) = strip k L m a b ∪ skin k L m (b+1) := by
  ext x
  simp only [strip,skin,Nat.add_sub_cancel,Finset.mem_union,Finset.mem_sdiff]
  have hu : x ∈ region k L m b → x ∈ region k L m (b+1) :=
    fun hx => region_mono _ _ _ (Nat.le_succ b) hx
  have hl : x ∈ region k L m (a-1) → x ∈ region k L m b :=
    fun hx => region_mono _ _ _ (show a-1 ≤ b by omega) hx
  tauto

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
