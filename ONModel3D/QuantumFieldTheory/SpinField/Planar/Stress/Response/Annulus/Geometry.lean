module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Finite

/-! Rounding a physical annulus center to the lattice leaves the two support sets on the required sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open NonGaussian Mesh
open Mesh.Root (Nets)
open Height.Distance (Profile)
open scoped Classical



variable {I : Type} {N : Nets} {b : Bool} {w : Nets.Sample} {n : ℕ}
    {L h M v d : ℝ} {p : Point 2}

def center (n : ℕ) (p : Point 2) : Site := Mesh.Root.nearest ((n:ℝ) • p)

theorem center_le (n : ℕ) (p : Point 2) :
    ‖(n:ℝ) • p - Grid.embed (center n p)‖ ≤ 1 := by
  have hx := Mesh.Root.phase_mem ((n:ℝ) • p)
  have he := Mesh.Root.norm_offset_le (Mesh.Root.phase ((n:ℝ) • p))
  rw [Mesh.Root.offset, Set.indicator_of_mem hx] at he
  exact he

theorem scaled (hn : 0 < n) (q p : Point 2) :
    (n:ℝ) * ‖(mesh n).val • q - p‖ = ‖q - (n:ℝ) • p‖ := by
  nth_rw 1 [← Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  rw [← norm_smul,
    smul_sub, smul_smul, mesh_val hn, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    one_smul]

def width (n : ℕ) (v : ℝ) : ℝ := 3/4 * ((n:ℝ)*v)

theorem inner_le (hn : 0 < n) (hv : 4 ≤ (n:ℝ)*v)
    (x : Site) (hx : x ∈ Support.inner (mesh n) p v) :
    ‖x-center n p‖ ≤ 3*width n v := by
  have ht := mul_le_mul_of_nonneg_left (Support.mem_patch.mp hx) (Nat.cast_nonneg (α:=ℝ) n)
  change (n:ℝ) * ‖(mesh n).val • Grid.embed x - p‖ ≤ _ at ht
  rw [scaled hn] at ht
  rw [← Grid.norm_embed, Grid.embed_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((n:ℝ) • p) _).trans
    ((add_le_add ht (center_le n p)).trans ?_)
  unfold width
  linarith

theorem exterior_gt [Fintype I] (hn : 0 < n) (hv : 4 ≤ (n:ℝ)*v)
    (T : Grid.Table I) (x : Site) (hx : x ∈ Support.exterior T (mesh n) h p v) :
    40*width n v < ‖x-center n p‖ := by
  have ht := mul_lt_mul_of_pos_left (Support.exterior_far hx) (Nat.cast_pos.mpr hn)
  change _ < (n:ℝ) * ‖(mesh n).val • Grid.embed x - p‖ at ht
  rw [scaled hn] at ht
  rw [← Grid.norm_embed, Grid.embed_sub]
  have hc := center_le n p
  rw [norm_sub_rev] at hc
  unfold width
  linarith [norm_sub_le_norm_sub_add_norm_sub (Grid.embed x)
    (Grid.embed (center n p)) ((n:ℝ) • p)]

theorem wide (hℓ : N.length b = n*h) (hv : 8*h ≤ v) :
    4 ≤ (n:ℝ)*v ∧ 8 * N.length b ≤ (n:ℝ)*v := by
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_left_comm, ← hℓ] at ht
  exact ⟨by linarith [N.length_four b], ht⟩

theorem width_range (hℓ : N.length b = n*h) (hu : h*M/65536 ≤ v)
    (hv : v ≤ h*M) :
    M * N.length b / 131072 ≤ width n v ∧ width n v ≤ 4 * M * N.length b := by
  have hx := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)
  have hy := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
  unfold width
  rw [hℓ]
  constructor <;> linarith

/-- The projected table contains all ordinary reports of the indicated physical core. -/
def Core (N : Nets) (b : Bool) (w : Nets.Sample) (e : I ↪ Index N L)
    (n : ℕ) (p : Point 2) (v : ℝ) : Prop :=
  ∀ i : Site, ‖(mesh n).val • N.point w (b,i) - p‖ ≤ 32*v →
    ∃ j q, e j = .inl q ∧ q.val = i

theorem Core.complete {e : I ↪ Index N L} (he : Core N b w e n p v)
    (hn : 0 < n) (hℓ : N.length b = n*h) (hv : 8*h ≤ v) :
    Complete N b w e (center n p) (width n v) := by
  intro i hi
  apply he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  rw [scaled hn]
  have hc := center_le n p
  rw [norm_sub_rev] at hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Grid.embed (center n p)) _).trans
    ((add_le_add hi hc).trans ?_)
  obtain ⟨hs,ht⟩ := wide hℓ hv
  unfold width
  linarith

theorem cell {i : Site} (hn : 0 < n) (hh : 0 < h) (hs : h ≤ 1)
    (hℓ : N.length b = n*h) (hw : Root.phaseIn b w) (hd : 0 ≤ d)
    (hi : ‖(mesh n).val • N.point w (b,i)‖ ≤ d+36) :
    i ∈ Grid.Net.cells N.k ((d+4)/h) := by
  have hL : 1 ≤ (d+4)/h := (one_le_div hh).mpr (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (mesh n).property.le, mesh_val hn,
    inv_mul_le_iff₀ (by positivity)] at hi
  apply (Root.radial_position N b w hL _).mpr
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hi (hw.zero N)))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have eq : N.length b * (100 * ((d+4)/h)) = n * (100 * (d+4)) := by
    rw [hℓ]
    field_simp
  rw [eq, hℓ]
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

theorem core_of_range {e : I ↪ Index N ((d+4)/h)}
    (hn : 0 < n) (hh : 0 < h) (hs : h ≤ 1)
    (hℓ : N.length b = n*h) (hw : Root.phaseIn b w)
    (hd : 0 ≤ d) (hp : ‖p‖ ≤ d+2) (hm : h*M ≤ 1)
    (hu : 8*h ≤ v) (hv : v ≤ h*M)
    (he : ∀ j : Grid.Net.Index N.k ((d+4)/h),
      radius ((mesh n).val • N.point w (b,j.val) - p) ≤ 100*(h*M) →
       Sum.inl j ∈ Set.range e) :
    Core N b w e n p v := by
  intro i hi
  have hx : ‖(mesh n).val • N.point w (b,i)‖ ≤ d+36 :=
    (norm_le_norm_sub_add _ p).trans ((add_le_add hi hp).trans (by linarith))
  let q : Grid.Net.Index N.k ((d+4)/h) := ⟨i,cell hn hh hs hℓ hw hd hx⟩
  have hr := (Collision.Ring.radius_le_two_norm _).trans
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨j,hj⟩ := he q (hr.trans (by linarith))
  exact ⟨j,q,hj,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
