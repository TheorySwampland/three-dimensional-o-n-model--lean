module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Avoid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Cell

/-! A family of interpolation grids in a complete parity cell. The spacing in each
coordinate may be zero, so the same construction works at every cell size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset

abbrev Triple := Fin 3 → ℕ

def cube (k : ℕ) : Finset Triple := Fintype.piFinset fun _ => range k

theorem card_cube (k : ℕ) : #(cube k) = k^3 := by
  simp [cube, Fintype.card_piFinset]

/-- Number of admissible spacings in one coordinate, including zero. -/
def width (d k : ℕ) : ℕ := d / (8 * k^2) + 1

/-- Move toward the more distant endpoint, by an even number of lattice steps. -/
def stride (o : Site) (d : ℕ) (x : Site) (c : Fin 3) : ℤ :=
  if 2 * x c ≤ 2 * (o c + d * ((x c - o c) / d)) + (d - 1) then 2 else -2

def sample (o : Site) (d : ℕ) (x : Site) (q i : Triple) : Site :=
  fun c => x c + stride o d x c * Mirror.step (q c) (i c)

variable {o x : Site} {d k : ℕ} {q i : Triple}

theorem sample_injective (o : Site) (d : ℕ) (x : Site) (i : Triple) :
    Function.Injective (fun q => sample o d x q i) := by
  intro q q' h
  funext c
  have hs : stride o d x c ≠ 0 := by unfold stride; split <;> norm_num
  have he := mul_left_cancel₀ hs (add_left_cancel (congrFun h c))
  have hi : ((i c:ℤ)+1)^2 ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hi he

theorem sample_mem (o : Site) (hd : 1 ≤ d) (x : Site) (hq : q ∈ cube (width d k))
    (hi : i ∈ cube k) : sample o d x q i ∈ cell o d x := by
  have h (c : Fin 3) : 0 ≤ Mirror.step (q c) (i c) ∧ 8 * Mirror.step (q c) (i c) ≤ d := by
    have hq' : q c ≤ d / (8 * k^2) :=
      Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hq c))
    obtain ⟨hl,hu⟩ := Mirror.step_bounds (q c) (mem_range.mp (Fintype.mem_piFinset.mp hi c))
    have hb : q c * (8 * k^2) ≤ d :=
      (Nat.mul_le_mul_right _ hq').trans (Nat.div_mul_le_self _ _)
    have hb' : (q c:ℤ) * (8 * (k:ℤ)^2) ≤ d := by exact_mod_cast hb
    exact ⟨by omega, by linarith⟩
  refine mem_cell.mpr ⟨hd, fun c => ?_, fun c => ?_⟩
  · have hx := (grid_interval (a := o c) (u := x c) hd).mpr rfl
    have hh := h c
    refine (grid_interval hd).mp ?_
    simp only [sample, stride]
    split <;> omega
  · simp only [sample, stride]
    split <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
