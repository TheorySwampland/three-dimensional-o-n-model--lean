module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair

/-!
# Simultaneous axial and diagonal cuts

The two parameter lines each have a holomorphic interpolation by a
normal transfer. The support margins absorb every translation along
the other line in the sampling square.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)
open Construction.Chart

variable {X Y : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {i k : Fin 3} {S : ℕ} {A B : Set Site} {C : ℝ}

def plane (hik : i ≠ k) : Bool → Normal
  | false => Normal.axis i
  | true => Normal.diag i k hik 1 (.inl rfl)

def offset (hik : i ≠ k) (z : Bool → ℂ) : Site :=
  index unit (z false) • (plane hik false).v + index unit (z true) • (plane hik true).v

def sample (ν : ProbabilityMeasure (SpinConfiguration 2)) (hik : i ≠ k)
    (X Y : Observable) (z : Bool → ℂ) : ℂ :=
  raw ν (shift (offset hik z) X) Y

theorem offset_path (hik : i ≠ k) (t : ℤ) :
    offset hik (path t) = t • (Normal.axis k).v := by
  simp only [offset,path,Bool.false_eq_true,ite_false,ite_true,← Int.cast_neg,index_int,
    plane,Normal.diag_v_axis,one_smul,neg_smul,smul_add,neg_add_cancel_left]

private theorem offset_update (hik : i ≠ k) (z : Bool → ℂ) (b : Bool) (w : ℂ) :
    offset hik (Function.update z b w) = index unit w • (plane hik b).v +
      index unit (z (!b)) • (plane hik (!b)).v := by
  cases b
  · simp [offset]
  · simp [offset,add_comm]

private theorem other_height (hik : i ≠ k) {z : ℂ} (hz : z ∈ Grid unit S) (b : Bool) :
    -(2 * (S : ℤ)) ≤ (plane hik b).ht (index unit z • (plane hik (!b)).v) := by
  have h : |index unit z| ≤ (S : ℤ) := by
    have he := index_bound hz
    rw [unit_val,mul_one] at he
    exact_mod_cast he
  have h' := abs_le.mp h
  rw [map_zsmul,smul_eq_mul]
  cases b <;> simp [plane,hik,hik.symm] <;> omega

private theorem square_bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal)
    (l : ℤ) (hX : ∀ σ, |X σ| ≤ C) :
    Construction.Transfer.reflect n ν.toMeasure l X X ≤ C ^ 2 := by
  have ht : ∀ᵐ σ ∂ν.toMeasure, ‖X σ * X (σ ∘ n.mirror l)‖ ≤ C ^ 2 := by
    refine ae_of_all _ fun σ => ?_
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (hX σ) (hX _) (abs_nonneg _) ((abs_nonneg _).trans (hX σ))
  unfold Construction.Transfer.reflect
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const ht)

/-- The margins in the two normal heights needed for interpolation. -/
def Fits (hik : i ≠ k) (S : ℕ) (A B : Set Site) : Prop :=
  ∀ b : Bool, ∃ t : ℤ, (∀ x ∈ A, t + 2 * (S : ℤ) ≤ (plane hik b).ht x) ∧
    (∀ y ∈ B, (plane hik b).ht y ≤ t - 2 * (2 * (scale : ℤ) * S))

theorem sections (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hA : A.Finite) (hB : B.Finite)
    (hX : IsLocalL2 ν.toMeasure A X) (hY : IsLocalL2 ν.toMeasure B Y)
    (hx : ∀ σ, |X σ| ≤ C) (hy : ∀ σ, |Y σ| ≤ C) (hs : 0 < S)
    (hf : Fits hik S A B) :
    Sections unit S (scale * (S : ℝ)) (C^2) (Slide.sample ν hik X Y) := by
  intro z hz b
  let a := index unit (z (!b)) • (plane hik (!b)).v
  obtain ⟨t,hhi,hlo⟩ := hf b
  have hhigh : (a + ·) '' A ⊆ {x | t ≤ (plane hik b).ht x} := by
    rintro _ ⟨x,hx,rfl⟩
    change t ≤ (plane hik b).ht (a + x)
    rw [map_add]
    have ha : -(2 * (S : ℤ)) ≤ (plane hik b).ht a := other_height hik (hz _) _
    linarith only [ha,hhi x hx]
  have hlow : B ⊆ {x | (plane hik b).ht x ≤ t - 2 * (2 * (scale : ℤ) * S)} :=
    fun x h => hlo x h
  obtain ⟨H,hD,hbound,heq⟩ := Construction.Transfer.translate_disk (plane hik b) hr
    (hA.image (a + ·)) hB hhigh hlow (hX.shift_image hr a) hY
    (R := 2 * (scale * (S : ℝ))) unit.property (by rw [unit_val,mul_one]; push_cast; linarith)
  refine ⟨H,hD,fun w hw => (hbound _ hw).trans ?_,fun w hw => ?_⟩
  · have h₁ := square_bound ν (plane hik b) t (X := shift a X) (C := C) (fun σ => hx _)
    have h₂ := square_bound ν (plane hik b) (t - 2 * (2 * (scale : ℤ) * S)) hy
    linarith only [h₁,h₂]
  have hr₁ : (1 : ℝ) ≤ scale := by exact_mod_cast scale_pos
  have hr₂ : (0 : ℝ) < S := Nat.cast_pos.mpr hs
  have hi : |(index unit w : ℝ) * unit.val| < 2 * (scale * (S : ℝ)) :=
    (index_bound hw).trans_lt (by nlinarith only [hr₁,hr₂])
  have he := heq (index unit w) hi
  change H (scaled unit (index unit w)) =
    (raw ν (shift (index unit w • (plane hik b).v) (shift a X)) Y : ℂ) at he
  rw [hw.1,shift_shift] at he
  rw [he,Slide.sample,offset_update]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
