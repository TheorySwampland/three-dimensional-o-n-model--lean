module

public import UniqueCFT.Geometry.Crown.Net
public import UniqueCFT.Entropy.Half.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Cover only the occupied part of the separated pair. Its two
centres may move independently. The cover counts occupied cells
at the local clearance, with no charge for their separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open UniqueCFT.Geometry.Crown UniqueCFT.Entropy.Half Finset

def span (n : ℕ) (r : ℝ) := 10^7 * (n:ℝ) * r

def count (n : ℕ) := 1600 * (1 + 10^7)^2 * (n:ℝ)^2

theorem count_nonneg (n : ℕ) : 0 ≤ count n := by unfold count; positivity

def Localized (n : ℕ) (P Q : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ c : Bool → ℂ,
    (∀ z ∈ P, ∃ i, ‖z - c i‖ ≤ 2*span n r) ∧
    ∀ z ∈ P, ∀ w ∈ Q, r ≤ dist z w

variable {n : ℕ} {r : ℝ} {P Q : Set ℂ}

theorem Localized.disjoint (h : Localized n P Q) : Disjoint P Q := by
  obtain ⟨_,hr,_,_,hp⟩ := h
  exact Set.disjoint_left.mpr fun z hz hw => hr.not_ge (by simpa using hp z hz z hw)

theorem Localized.bounded (h : Localized n P Q) : Bornology.IsBounded P := by
  obtain ⟨r,_,c,hp,_⟩ := h
  refine isBounded_iff_forall_norm_le.mpr ⟨2*span n r + ‖c true‖ + ‖c false‖,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := hp z hz
  have ht := norm_le_norm_sub_add z (c i)
  cases i <;> linarith only [hi,ht,norm_nonneg (c true),norm_nonneg (c false)]

private def grid (hn : 1 ≤ n) (hr : 0 < r) : Layout where
  X := 1000*r
  d := 100*r
  δ := r
  s := 0
  c := 1
  R := span n r
  positive := hr
  thin := le_rfl
  wide := le_of_eq (by ring)
  room := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold span
    linarith only [mul_le_mul_of_nonneg_right h hr.le,hr]
  sine := le_rfl
  small := by norm_num
  cosine := by norm_num
  upper := le_rfl
  unit := by norm_num

theorem cover_one (hn : 1 ≤ n) (hr : 0 < r) {ι : Type*} (p : ι → ℂ)
    (A : Finset ι) (c : ℂ) (h : ∀ i ∈ A, ‖p i - c‖ ≤ 2*span n r) :
    ∃ J : Finset Disk, (J.card : ℝ) ≤ count n ∧
      (∀ z ∈ J, z.2 = r/5 ∧ ∃ i ∈ A, ‖p i - z.1‖ ≤ z.2) ∧
      ∀ i ∈ A, ∃ z ∈ J, ‖p i - z.1‖ ≤ z.2 := by
  classical
  obtain ⟨J,hc,hz,hi⟩ := (grid hn hr).disk_cover (fun i => p i - c) A h
  let f (z : Disk) : Disk := (c + z.1, z.2)
  have he (i : ι) (z : Disk) : p i - (f z).1 = p i - c - z.1 := (sub_add_eq_sub_sub ..)
  refine ⟨J.image f,(Nat.cast_le.mpr card_image_le).trans (hc.trans ?_),?_,?_⟩
  · have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    change 1600 * (1 + span n r / r)^2 ≤ _
    rw [span,mul_div_cancel_right₀ _ hr.ne',count,mul_assoc 1600,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hh]) 2) (by norm_num)
  · intro z hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨hd,i,hA,hh⟩ := hz w hw
    exact ⟨hd,i,hA,by rw [he]; exact hh⟩
  · intro i ha
    obtain ⟨z,hz,hu⟩ := hi i ha
    exact ⟨_,mem_image_of_mem _ hz,by rw [he]; exact hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
