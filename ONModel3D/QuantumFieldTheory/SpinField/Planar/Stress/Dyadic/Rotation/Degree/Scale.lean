module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Average

/-! # Dyadic smoothing compatible with both difference identities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset

abbrev Axis := ℕ → Node

/-- A pair of binary averages at each scale strictly below `2^n`. -/
def smear (a b : Axis) : ℕ → Field → Field
  | 0, f => f
  | n+1, f => mix (a n) (mix (b n) (smear a b n f))

def smooth (a b : Axis) (n : ℕ) (f : Field) : Field :=
  smear a b n (smear dx dy n f)

theorem smear_mix (a b : Axis) (n : ℕ) (d : Node) (f : Field) :
    smear a b n (mix d f) = mix d (smear a b n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smear, ih, mix_comm (b n) d, mix_comm (a n) d, ← smear]

theorem smooth_succ (a b : Axis) (n : ℕ) (f : Field) :
    smooth a b (n+1) f = mix (a n) (mix (b n)
      (mix (dx n) (mix (dy n) (smooth a b n f)))) := by
  rw [smooth, smear, smear, smear_mix, smear_mix]
  rfl

theorem smooth_x (n : ℕ) (f : Field) :
    smooth dx dx (n+1) f = along (dx n) (dy n) (smooth dx dx n f) :=
  smooth_succ dx dx n f

theorem smooth_y (n : ℕ) (f : Field) :
    smooth dy dy (n+1) f = along (dy n) (dx n) (smooth dy dy n f) := by
  rw [smooth_succ, mix_comm (dx n) (dy n)]
  rfl

theorem smooth_xy (n : ℕ) (f : Field) :
    smooth dx dy (n+1) f = blend (dx n) (dy n) (smooth dx dy n f) := by
  rw [smooth_succ, mix_comm (dy n) (dx n)]
  rfl

theorem smooth_preserves_x {m a : Field} (ha : diff (dx 0) m = diff (dy 0) a) (n : ℕ) :
    diff (dx n) (smooth dx dy n m) = diff (dy n) (smooth dx dx n a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [smooth_xy, smooth_x, dx_succ, dy_succ]
    exact blend_preserves ih

theorem smooth_preserves_y {m c : Field} (hc : diff (dy 0) m = diff (dx 0) c) (n : ℕ) :
    diff (dy n) (smooth dx dy n m) = diff (dx n) (smooth dy dy n c) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [smooth_xy, blend_comm, smooth_y, dx_succ, dy_succ]
    exact blend_preserves ih

def Small (a : Axis) := ∀ n, (a n).1 ≤ 2^n ∧ (a n).2 ≤ 2^n

theorem small_dx : Small dx := by simp [Small, dx]
theorem small_dy : Small dy := by simp [Small, dy]

theorem inside {z w d : Node} {m h : ℕ} (hw : w ∈ square z m)
    (hd : d.1 ≤ h ∧ d.2 ≤ h) : w+d ∈ square z (m+h) := by
  rw [mem_square] at hw ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- The extra pair of averages only uses points within two side lengths. -/
theorem smear_local {a b : Axis} (ha : Small a) (hb : Small b)
    (n : ℕ) (f : Field) (P : ℝ → Prop)
    (hp : ∀ x y, P x → P y → P ((x+y)/2))
    (z : Node) (l : ℕ) (hf : ∀ w ∈ square z (l+2*2^n-1), P (f w)) :
    ∀ w ∈ square z l, P (smear a b n f w) := by
  induction n generalizing l with
  | zero =>
    intro w hw
    exact hf w (square_mono z (by omega) hw)
  | succ n ih =>
    have hn : 0 < (2:ℕ)^n := by positivity
    rw [pow_succ] at hf
    have h := ih (l+2*2^n) fun w hw => hf w (square_mono z (by omega) hw)
    intro w hw
    have h₁ : w ∈ square z (l+2^n) := square_mono z (by omega) hw
    have h₂ : w+a n ∈ square z (l+2^n) := inside hw (ha n)
    have h₃ (v : Node) (hv : v ∈ square z (l+2^n)) :
        P (mix (b n) (smear a b n f) v) := by
      refine hp _ _ (h v (square_mono z (by omega) hv)) ?_
      exact h _ (square_mono z (by omega) (inside hv (hb n)))
    exact hp _ _ (h₃ _ h₁) (h₃ _ h₂)

theorem smooth_one {n : ℕ} {f : Field} {z : Node}
    (hf : ∀ w ∈ square z (4*2^n), f w = 1) : smooth dx dy n f z = 1 := by
  have hn : 0 < (2:ℕ)^n := by positivity
  have hp (x y : ℝ) (hx : x = 1) (hy : y = 1) : (x+y)/2 = 1 := by rw [hx,hy]; norm_num
  refine smear_local small_dx small_dy n _ (· = 1) hp z 1 ?_ z (mem_square.mpr (by omega))
  refine smear_local small_dx small_dy n _ (· = 1) hp z _ ?_
  intro w hw
  exact hf w (square_mono z (by omega) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
