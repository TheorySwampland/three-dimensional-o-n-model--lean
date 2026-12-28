module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Geometric

/-!
# Two normal directions and one transverse displacement

A positive coordinate step and a face-diagonal step have a purely
transverse difference. Interpolate their two integer parameters on a
square and restrict the resulting polynomial to its anti-diagonal.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open Metric Construction.Chart

/-- Use lattice units for both normal directions. -/
def unit : Critical.Spacing := ⟨1,one_pos⟩

@[simp] theorem unit_val : unit.val = 1 := rfl

/-- Integer enlargement needed for the two-coordinate interpolation. -/
def scale : ℕ := ⌈64 * dimensionCost Bool * dimensionCost Bool⌉₊ + 1

theorem scale_pos : 0 < scale := Nat.succ_pos _

private theorem ratio :
    1 / (scale : ℝ) ≤ 1 / 2 ∧ dimensionCost Bool * (1 / scale) ≤ 1 / 32 ∧
      dimensionCost Bool * (dimensionCost Bool * (1 / scale)) ≤ 1 / 2 := by
  have hD := one_le_dimensionCost Bool
  have hs : (0 : ℝ) < scale := Nat.cast_pos.mpr scale_pos
  have h : 64 * dimensionCost Bool * dimensionCost Bool ≤ (scale : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h₂ : dimensionCost Bool * (dimensionCost Bool * (1 / scale)) ≤ 1 / 64 := by
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ hs]
    linarith only [h]
  have h₁ := (le_mul_of_one_le_left (by positivity : 0 ≤ dimensionCost Bool * (1 / scale))
    hD).trans h₂
  have h₀ := (le_mul_of_one_le_left (by positivity : 0 ≤ (1 : ℝ) / scale) hD).trans h₁
  exact ⟨h₀.trans (by norm_num), h₁.trans (by norm_num), h₂.trans (by norm_num)⟩

def expense (M : ℝ) : ℝ := dimensionCost Bool * (M + 8 * M) + 8 * M

private theorem interpolate_square {s M : ℝ} {F : (Bool → ℂ) → ℂ}
    (hs : 0 < s) (hM : 0 ≤ M) (hF : Sections unit s (scale * s) M F)
    {m : ℕ} (hm : 0 < m) (hms : (m : ℝ) ≤ s) :
    ∃ G : (Bool → ℂ) → ℂ, Differentiable ℂ G ∧
      (∀ z, (∀ i, ‖z i‖ ≤ s) → ‖G z‖ ≤ dimensionCost Bool * (M + 8 * M)) ∧
      ∀ z, (∀ i, z i ∈ Grid unit s) → ‖F z - G z‖ ≤ 8 * M * (1 / 32 : ℝ)^m := by
  have hD := dimensionCost_pos Bool
  have hscale : (0 : ℝ) < scale := Nat.cast_pos.mpr scale_pos
  have hq := ratio
  have hgeom : Geometric unit s (8 * M) (dimensionCost Bool * (1 / scale)) F := by
    intro l hl hls z hz
    have hqs : s ≤ 1 / (scale : ℝ) * (scale * s) := by
      rw [← mul_assoc,one_div,inv_mul_cancel₀ hscale.ne',one_mul]
    have h := hF.error (by positivity) hM (by positivity) hq.1 hqs hl hls hz
    simpa only [Fintype.card_bool,Nat.cast_ofNat,show (2 : ℝ) * (4 * M) = 8 * M by ring] using h
  have hb (z : Bool → ℂ) (hz : ∀ i, z i ∈ Grid unit s) : ‖F z‖ ≤ M := by
    obtain ⟨H,_,hB,he⟩ := hF z hz true
    have he' := he (z true) (hz true)
    rw [Function.update_eq_self] at he'
    rw [← he']
    apply hB
    rw [mem_ball,dist_zero_right]
    have hlo : 1 ≤ (scale : ℝ) := by exact_mod_cast scale_pos
    exact (hz true).2.trans_lt (by nlinarith)
  have hms' : (m : ℝ) * unit.val ≤ s := by simpa using hms
  exact ⟨_,regular_differentiable unit s m F,
    fun _ hz => hgeom.bound (by positivity) (by positivity) hq.2.2 hM hb hm hms' hz,
    fun z hz => (norm_sub_rev _ _).le.trans
      ((hgeom m hm hms' z hz).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hq.2.1 m) (by positivity)))⟩

def path (t : ℂ) (b : Bool) : ℂ := if b then t else -t

@[simp] theorem norm_path (t : ℂ) (b : Bool) : ‖path t b‖ = ‖t‖ := by
  cases b <;> simp [path]

@[simp] theorem scaled_int (i : ℤ) : scaled unit i = i := by simp [scaled]

@[simp] theorem index_int (i : ℤ) : index unit (i : ℂ) = i := by
  simpa only [scaled_int] using index_scaled unit i

private theorem path_mem {u : ℤ} {s : ℝ} (hu : |(u : ℝ)| ≤ s) (b : Bool) :
    path u b ∈ Grid unit s := by
  cases b
  · simpa only [unit_val,mul_one,scaled_int,Int.cast_neg,path,Bool.false_eq_true,ite_false]
      using (scaled_mem (a := unit) (s := s) (i := -u) (by simpa using hu))
  · simpa only [scaled_int,path,ite_true]
      using (scaled_mem (a := unit) (s := s) (i := u) (by simpa using hu))

/-- The interpolation radius for 2m differences of stride d. -/
def width (m d : ℕ) : ℕ := 128 * (m * d)

private theorem error_power {u d : ℕ} (hu : 0 < u) (hd : 1 ≤ d) (m : ℕ) :
    (1 / 32 : ℝ) ^ (m * d) ≤ ((u : ℝ) / (32 * d)) ^ m := by
  have ha : 32 * (d : ℝ) ≤ (32 : ℝ)^d := by
    induction d,hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,h]
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Nat.mul_comm,pow_mul,one_div_pow]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (by positivity) hu' (by positivity) ha) m

theorem square_difference {m u d : ℕ} (hm : 0 < m) (hu : 0 < u) (hud : u ≤ d)
    {M : ℝ} (hM : 0 ≤ M)
    {F : (Bool → ℂ) → ℂ} (hF : Sections unit (width m d) (scale * (width m d : ℝ)) M F)
    {f : ℕ → ℝ} (hf : ∀ j : ℕ, (f j : ℂ) = F (path (((j : ℤ) - m) * (u : ℤ) : ℤ))) :
    |(fwdDiff 1)^[2*m] f 0| ≤ expense M * ((u : ℝ) / (16 * d))^(2*m) := by
  have hd := hu.trans_le hud
  have hs : 0 < width m d := by unfold width; positivity
  have hms : 2 * m * d ≤ width m d := by
    rw [mul_assoc]
    unfold width
    omega
  obtain ⟨G,hG,hb,he⟩ := interpolate_square (Nat.cast_pos.mpr hs) hM hF
    (show 0 < 2 * m * d by positivity) (by exact_mod_cast hms)
  let z := -((m : ℂ) * u)
  let r := 2 * ((m : ℝ) * d)
  let P : ℂ → ℂ := G ∘ path
  have hpath : Differentiable ℂ path := by
    apply differentiable_pi.mpr
    intro b
    cases b
    · exact differentiable_id.neg
    · exact differentiable_id
  have hP : Differentiable ℂ P := hG.comp hpath
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hud' : (u : ℝ) ≤ d := by exact_mod_cast hud
  have hmd' := mul_le_mul_of_nonneg_left hud' (Nat.cast_nonneg (α := ℝ) m)
  have hmd : 0 < (m : ℝ) * d := by positivity
  have hz : z ∈ ball (0 : ℂ) r := by
    simp only [mem_ball,dist_zero_right,z,r,norm_neg,norm_mul,Complex.norm_natCast]
    linarith only [hmd,hmd']
  have hb' : ∀ u ∈ ball (0 : ℂ) (r + ((2*m : ℕ) : ℝ) * (32 * d)),
      ‖P u‖ ≤ dimensionCost Bool * (M + 8 * M) := by
    intro u hu
    refine hb _ fun b => ?_
    rw [norm_path]
    rw [mem_ball,dist_zero_right] at hu
    unfold width
    dsimp only [r] at hu
    push_cast at hu ⊢
    linarith only [hu,hmd]
  have he' (j : ℕ) (hj : j ≤ 2 * m) :
      ‖(f j : ℂ) - P (z + j * (u : ℝ))‖ ≤ 8 * M * ((u : ℝ) / (32 * d))^(2*m) := by
    let a : ℤ := ((j : ℤ) - m) * u
    have heq : z + (j : ℂ) * (u : ℝ) = (a : ℂ) := by
      unfold z a
      push_cast
      ring
    have ha : |(a : ℝ)| ≤ width m d := by
      have hu : |(j : ℝ) - m| ≤ (m : ℝ) := by
        have h : (j : ℝ) ≤ 2 * m := by exact_mod_cast hj
        rw [abs_le]
        constructor <;> linarith
      unfold a width
      push_cast
      rw [abs_mul,abs_of_pos hu']
      exact (mul_le_mul_of_nonneg_right hu hu'.le).trans (by linarith only [hmd,hmd'])
    rw [hf,heq]
    exact (he _ (path_mem ha)).trans (mul_le_mul_of_nonneg_left
      (error_power hu hd (2*m)) (by positivity))
  refine (disk_difference hu' hud' hP hb' hz he').trans_eq ?_
  rw [mul_left_comm ((2 : ℝ) ^ _) (8 * M),← mul_pow,
    show (2 : ℝ) * (u / (32 * d)) = u / (16 * d) by rw [← mul_div_assoc]; ring,← add_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
