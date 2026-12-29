module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Smeared

/-! # Common support and energy bounds for two magnetic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Current.Lattice.Layer (load load_loaded Loaded mesh mesh_pos size size_nonneg
  variance_form)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Chain (variance)
open NonGaussian.Threshold (betaChi_pos)

variable {f k : SpinTest 2} {B R : ℝ} {b : Spacing}

theorem loaded_pair (z : Spacing → Spacing) (hf : HasCompactSupport ⇑f)
    (hk : HasCompactSupport ⇑k) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧
      (∀ b c, Loaded z b B R fun x => load z b f x c) ∧
      (∀ b c, Loaded z b B R fun x => load z b k x c) := by
  obtain ⟨a,r,ha,hf'⟩ := load_loaded z f hf
  obtain ⟨d,t,hd,hk'⟩ := load_loaded z k hk
  have hm {b : Spacing} {w : Site → ℝ} {u v : ℝ} (h : Loaded z b u v w)
      (hu : u ≤ max a d) (hv : v ≤ max r t) : Loaded z b (max a d) (max 1 (max r t)) w :=
    ⟨fun x => (h.bound x).trans (mul_le_mul_of_nonneg_right hu (mesh_pos _ _).le),
      fun x hx => (h.support x hx).trans (hv.trans (le_max_right _ _))⟩
  exact ⟨_,_,lt_max_of_lt_left ha,lt_max_of_lt_left one_pos,
    fun b c => hm (hf' b c) (le_max_left _ _) (le_max_left _ _),
    fun b c => hm (hk' b c) (le_max_right _ _) (le_max_right _ _)⟩

theorem loaded_box {w : Site → ℝ} (hw : Loaded z b B R w) {m : ℕ} (hm : 2*R ≤ m)
    {x : Site} (hx : w x ≠ 0) : x ∈ box (m * meshRadius b) := by
  have hn : 0 < (meshRadius b:ℝ) := Nat.cast_pos.mpr (meshRadius_pos b)
  have hr := (inv_le_iff_one_le_mul₀ hn).mp (inv_meshRadius_le b)
  rw [mem_box_norm, Nat.cast_mul]
  apply le_of_mul_le_mul_left _ b.property
  linarith only [hw.support x hx,hm,
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)]

theorem variance_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hB : 0 < B) (R : ℝ)
    (hp : ∀ b c, Loaded z b B R fun x => load z b f x c)
    (hq : ∀ b c, Loaded z b B R fun x => load z b k x c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ Λ : Finset Site,
      variance (freeGraph betaChi_pos.le Λ)
        (size (fun x : ↥Λ => load z (a i) f x.val) +
          size (fun x : ↥Λ => load z (a i) k x.val)) 1 ≤ C := by
  obtain ⟨C,hC,hc⟩ := form_bound hν hS ha h hμ (B := 4*B) (by positivity) R
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with i hi Λ
  let p := load z (a i) f
  let q := load z (a i) k
  let w (x : Site) := size p x + size q x
  have hw (x) : 0 ≤ w x := add_nonneg (size_nonneg _ _) (size_nonneg _ _)
  have hw' : Loaded z (a i) (4*B) R w := by
    constructor
    · intro x
      rw [abs_of_nonneg (hw x)]
      simp only [w,size,Fin.sum_univ_two,p,q]
      linarith only [(hp (a i) 0).bound x,(hp (a i) 1).bound x,
        (hq (a i) 0).bound x,(hq (a i) 1).bound x]
    intro x hx
    by_contra hn
    have hu (c) : p x c = 0 := by_contra fun h₀ => hn ((hp (a i) c).support x h₀)
    have hv (c) : q x c = 0 := by_contra fun h₀ => hn ((hq (a i) c).support x h₀)
    exact hx (by simp [w,size,hu,hv])
  have he : (size (fun x : ↥Λ => p x.val) + size (fun x : ↥Λ => q x.val)) =
      (fun x : ↥Λ => |w x.val|) := funext fun x => (abs_of_nonneg (hw x.val)).symm
  change variance _ (size (fun x : ↥Λ => p x.val) + size (fun x : ↥Λ => q x.val)) 1 ≤ C
  rw [he]
  exact (variance_form hν Λ w).trans (hi Λ w hw')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
