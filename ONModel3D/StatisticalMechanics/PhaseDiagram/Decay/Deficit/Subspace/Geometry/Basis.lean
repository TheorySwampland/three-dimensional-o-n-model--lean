module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Mesh
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mix.Coarse

/-! The global coordinates of the coarse field and the projection on each layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Terminal

variable {A ε b : ℝ} {R r k : ℕ} {p : ℤ}

/-- A common choice of low-frequency projections for all subdivisions, together
with an orthonormal frame on each part of the coarse region. -/
structure Basis (M : Mesh A R r p ε) (k : ℕ) (b : ℝ) where
  degree : 1 ≤ k
  bound : 1 ≤ b
  E : ℕ → Site → Site → ℝ
  low : ∀ d, 1 ≤ d → Low (origin p) d k b (E d)
  n : M.Part → ℕ
  v : ∀ i, Fin (n i) → Site → ℝ
  frame : ∀ i, Frame (origin p) (M.edge i) b (E (M.edge i)) (M.sites i) (n i) (v i)

theorem Resolution.basis (h : Resolution k b) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (M : Mesh A R r p ε) : Nonempty (Basis M k b) := by
  choose! E hE hF using h (origin p)
  choose n v hv using fun i => hF (M.edge i) (M.edges i).1 (M.sites i) (M.complete_part i)
  exact ⟨hk, hb, E, hE, n, v, hv⟩

namespace Basis

variable {M : Mesh A R r p ε} (P : Basis M k b)

/-- Indices of the screened vector. -/
abbrev Index := Σ i, Fin (P.n i)

def vec (a : P.Index) : Site → ℝ := P.v a.1 a.2

def onSites (a : P.Index) (x : ↥M.whole) : ℝ := P.vec a x

theorem support (a : P.Index) {x : Site} (hx : P.vec a x ≠ 0) : x ∈ M.sites a.1 := by
  obtain ⟨y, hy, h⟩ := (P.frame a.1).support a.2
  exact M.complete_part _ y hy (h x hx)

theorem support_whole (a : P.Index) {x : Site} (hx : P.vec a x ≠ 0) : x ∈ M.whole :=
  M.part_subset _ (P.support a hx)

theorem vec_eq_zero {i : M.Part} {a : P.Index} (h : a.1 ≠ i)
    {x : Site} (hx : x ∈ M.sites i) : P.vec a x = 0 := by
  by_contra he
  exact disjoint_left.mp (M.disjoint _ _ h) (P.support a he) hx

theorem coordinates : Coordinates M.whole P.vec where
  unit a := by
    refine Eq.trans (sum_subset (M.part_subset a.1) ?_).symm ((P.frame a.1).unit a.2)
    intro x _ hx
    have he : P.vec a x = 0 := by_contra fun hn => hx (P.support a hn)
    rw [he]
    norm_num
  orthogonal a b hab := by
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    by_cases he : i = j
    · subst j
      refine Eq.trans (sum_subset (M.part_subset i) ?_).symm
        ((P.frame i).orthogonal a b fun h => hab (congrArg (Sigma.mk i) h))
      intro x _ hx
      have hz : P.vec ⟨i, a⟩ x = 0 := by_contra fun hn => hx (P.support _ hn)
      rw [hz, zero_mul]
    · exact sum_eq_zero fun x _ => by
        by_cases hx : P.vec ⟨i, a⟩ x = 0
        · rw [hx, zero_mul]
        · rw [P.vec_eq_zero (a := ⟨j, b⟩) (Ne.symm he) (P.support _ hx), mul_zero]

/-- The global kernel in the basis representation. -/
def lowKernel (x y : Site) : ℝ := ∑ a, P.vec a x * P.vec a y

theorem kernel_layer {i : M.Part} {x : Site} (hx : x ∈ M.sites i) (y : Site) :
    P.lowKernel x y = P.E (M.edge i) x y := by
  classical
  rw [lowKernel, Fintype.sum_sigma, sum_eq_single i]
  · by_cases hy : y ∈ M.sites i
    · exact (P.frame i).kernel x hx y hy
    have hl := P.low (M.edge i) (M.edges i).1
    rw [hl.toLocal.zero (fun he => hy (M.complete_part i _ hx he))]
    refine sum_eq_zero fun a _ => ?_
    have hz : P.vec ⟨i, a⟩ y = 0 := by_contra fun hn => hy (P.support _ hn)
    rw [hz, mul_zero]
  · intro j _ hji
    exact sum_eq_zero fun a _ => by rw [P.vec_eq_zero (a := ⟨j, a⟩) hji hx, zero_mul]
  · simp

theorem unit_kernel (x y : Site) : P.E 1 x y = if x = y then 1 else 0 := by
  exact (sub_eq_zero.mp ((P.low 1 le_rfl).complement.zero_of_one P.degree x y)).symm

theorem kernel_face {x : Site} (hx : x ∈ surface A R r p) (y : Site) :
    P.lowKernel x y = if x = y then 1 else 0 := by
  have he := (mem_filter.mp hx).2
  have hl := (ordinary_zone (mem_filter.mp hx).1).2.2.2.1
  rw [he] at hl
  have hg := M.scales.face (by linarith [gap_nonneg A R r])
  rw [P.kernel_layer (i := none) hx, Mesh.edge, hg, P.unit_kernel]

theorem kernel_symm (x y : Site) : P.lowKernel x y = P.lowKernel y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem kernel_support {x y : Site} (h : P.lowKernel x y ≠ 0) : x ∈ M.whole ∧ y ∈ M.whole := by
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨P.support_whole a (left_ne_zero_of_mul ha), P.support_whole a (right_ne_zero_of_mul ha)⟩

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
