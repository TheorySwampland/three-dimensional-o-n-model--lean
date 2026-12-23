module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Graph

/-! Specialize the comparison to one window with independent amplitudes of its two charges, and to the same window with a further positive source. The latter may be a single active site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt

open StatisticalMechanics.LeeYang
open StatisticalMechanics.PhaseDiagram
open Bridge.Prediction Bridge.Chain Bridge.Chain.Projection
open scoped ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] {q ψ b a : I → ℝ}

/-- Mean of k negative marks at x and j insertions of the source d, under the double charge
tilt ψ and the source s. All amplitudes contain the prescribed radii. -/
def moment (g : Bridge.Graph I E) (q ψ : I → ℝ) (x : I) (s d : (I → Circle) → ℂ)
    (k j : ℕ) : ℝ :=
  mean (LY.energy g q) fun σ =>
    let z := XY.points I σ
    ((-Complex.I * conj (Clone.amplitude q z x)) ^ k * (-Complex.I * d z) ^ j *
      Complex.exp (-Complex.I * s z) *
      Complex.exp (∑ y, (ψ y:ℂ) * Clone.amplitude q z y ^ 2)).re

/-- Both charges of one window, with real amplitudes h and p. -/
def pair (b q : I → ℝ) (h p : ℝ) (z : I → Circle) : ℂ :=
  (h:ℂ) * planar b q z + (p:ℂ) * conj (planar b q z)

theorem planar_single [DecidableEq I] (q : I → ℝ) (x : I) (z : I → Circle) :
    planar (Pi.single x 1) q z = Clone.amplitude q z x := by
  rw [planar,Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => by
    rw [Pi.single_eq_of_ne hy,Complex.ofReal_zero,zero_mul],
    Pi.single_eq_same,Complex.ofReal_one,one_mul]

theorem value_moment {L : Type} [Fintype L] [DecidableEq I] (g : Bridge.Graph I E) (q ψ : I → ℝ)
    (x : I) (b : L → I → ℝ) (h p : L → ℝ) (d : (I → Circle) → ℂ) (k : ℕ) :
    value g q ψ x b h p k = moment g q ψ x (source b q h p) d k 0 := by
  refine congrArg (StatisticalMechanics.LeeYang.mean _) (funext fun σ => congrArg Complex.re ?_)
  ring

theorem slope_moment {L : Type} [Fintype L] [DecidableEq I] (g : Bridge.Graph I E) (q ψ : I → ℝ)
    (x : I) (b : L → I → ℝ) (h p h' p' : L → ℝ) (k : ℕ) :
    slope g q ψ x b h p h' p' k =
      moment g q ψ x (source b q h p) (source b q h' p') k 1 := by
  refine congrArg (StatisticalMechanics.LeeYang.mean _) (funext fun σ => congrArg Complex.re ?_)
  ring

/-- The consecutive marks at a site under the source of two windows, with arbitrary real
amplitudes and any nonnegative derivative direction. -/
theorem compare_two (g : Bridge.Graph I E) (q : I → ℝ) (hψ : 0 ≤ ψ) (x : I)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (h p ζ ω : ℝ) {h' p' ζ' ω' : ℝ}
    (hh : 0 ≤ h') (hp : 0 ≤ p') (hz : 0 ≤ ζ') (hw : 0 ≤ ω') (k : ℕ) :
    let s := fun z => pair b q h p z + pair a q ζ ω z
    let d := fun z => pair b q h' p' z + pair a q ζ' ω' z
    moment g q ψ x s d k 0 * moment g q ψ x s d (k+1) 1 ≤
      moment g q ψ x s d k 1 * moment g q ψ x s d (k+1) 0 := by
  classical
  intro s d
  let B : Bool → I → ℝ := fun i => cond i b a
  have hs (u v u' v' : ℝ) : source B q (fun i => cond i u u') (fun i => cond i v v') =
      fun z => pair b q u v z + pair a q u' v' z := by
    funext z
    simp only [source,Fintype.sum_bool,B,Bool.cond_true,Bool.cond_false,pair]
  have hc := compare g q hψ x (b := B) (h' := fun i => cond i h' ζ') (p' := fun i => cond i p' ω')
    (Bool.forall_bool.mpr ⟨ha,hb⟩) (fun i => cond i h ζ) (fun i => cond i p ω)
    (Bool.forall_bool.mpr ⟨hz,hh⟩) (Bool.forall_bool.mpr ⟨hw,hp⟩) k
  simpa only [value_moment g q ψ x B _ _ d,slope_moment,hs] using hc

/-- One window: compare along the sum of its two charges. -/
theorem compare_window (g : Bridge.Graph I E) (q : I → ℝ) (hψ : 0 ≤ ψ) (x : I)
    (hb : 0 ≤ b) (h p : ℝ) (k : ℕ) :
    let F := moment g q ψ x (pair b q h p) (pair b q 1 1)
    F k 0 * F (k+1) 1 ≤ F k 1 * F (k+1) 0 := by
  have hh := compare_two g q hψ x hb (le_refl (0 : I → ℝ)) h p 0 0 zero_le_one zero_le_one
    le_rfl le_rfl k
  have hz (u v : ℝ) : (fun z => pair b q u v z + pair (0 : I → ℝ) q 0 0 z) = pair b q u v := by
    funext z
    simp [pair]
  simpa only [hz] using hh

/-- A further positive source at one site, compared along the window. -/
theorem compare_active [DecidableEq I] (g : Bridge.Graph I E) (q : I → ℝ) (hψ : 0 ≤ ψ) (x c : I)
    (hb : 0 ≤ b) (h p ζ : ℝ) (k : ℕ) :
    let F := moment g q ψ x (fun z => pair b q h p z + (ζ:ℂ) * Clone.amplitude q z c)
      (pair b q 1 1)
    F k 0 * F (k+1) 1 ≤ F k 1 * F (k+1) 0 := by
  have ha : (0 : I → ℝ) ≤ Pi.single c 1 := Pi.single_nonneg.mpr zero_le_one
  have hh := compare_two g q hψ x hb ha h p ζ 0 (ζ' := 0) (ω' := 0) zero_le_one zero_le_one
    le_rfl le_rfl k
  have hs : (fun z => pair b q h p z + pair (Pi.single c 1) q ζ 0 z) =
      fun z => pair b q h p z + (ζ:ℂ) * Clone.amplitude q z c := by
    funext z
    simp [pair,planar_single]
  have hd : (fun z => pair b q 1 1 z + pair (Pi.single c 1) q 0 0 z) = pair b q 1 1 := by
    funext z
    simp [pair]
  simpa only [hs,hd] using hh

/-- The same source, compared along the active site. -/
theorem compare_site [DecidableEq I] (g : Bridge.Graph I E) (q : I → ℝ) (hψ : 0 ≤ ψ) (x c : I)
    (hb : 0 ≤ b) (h p ζ : ℝ) (k : ℕ) :
    let F := moment g q ψ x (fun z => pair b q h p z + (ζ:ℂ) * Clone.amplitude q z c)
      (fun z => Clone.amplitude q z c)
    F k 0 * F (k+1) 1 ≤ F k 1 * F (k+1) 0 := by
  have ha : (0 : I → ℝ) ≤ Pi.single c 1 := Pi.single_nonneg.mpr zero_le_one
  have hh := compare_two g q hψ x hb ha h p ζ 0 (h' := 0) (p' := 0) (ω' := 0) le_rfl le_rfl
    zero_le_one le_rfl k
  have hs : (fun z => pair b q h p z + pair (Pi.single c 1) q ζ 0 z) =
      fun z => pair b q h p z + (ζ:ℂ) * Clone.amplitude q z c := by
    funext z
    simp [pair,planar_single]
  have hd : (fun z => pair b q 0 0 z + pair (Pi.single c 1) q 1 0 z) =
      fun z => Clone.amplitude q z c := by
    funext z
    simp [pair,planar_single]
  simpa only [hs,hd] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt
end
