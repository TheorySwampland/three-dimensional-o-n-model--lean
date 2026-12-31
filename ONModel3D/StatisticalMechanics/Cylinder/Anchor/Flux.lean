module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Chain
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Fold
import Mathlib.Tactic

/-! A marked path in one coordinate lifts to the same path in the
radii of the full spins by the spherical flux identity. The spectator
weight may depend on every other coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open PhaseDiagram.Length (pole norm_pole pole_apply inner_pole)
open Mark (shellMean)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

variable {N : ℕ+} {a b : Fin N} {R : (V → SpinSpace N) → ℝ}

def pick (a : Fin N) (x : V → SpinSpace N) : V → ℝ := fun i => x i a

omit [DecidableEq V] in
theorem smooth_pick (a : Fin N) : ContDiff ℝ 1 (pick (V := V) a) := by
  exact contDiff_pi.mpr fun i => smooth i a

omit [Fintype V] in
theorem pick_shift (a : Fin N) (x : V → SpinSpace N) (i : V) (s : ℝ) :
    pick a (Mark.shift x i (pole a) s) = update (pick a x) i (pick a x i + s) := by
  have he : Mark.along (pole a) (V := V) = pick a := funext fun _ =>
    funext fun _ => inner_pole _ _
  simpa only [he] using Mark.along_shift (norm_pole a) x i s

omit [Fintype V] in
theorem pick_other (hab : b ≠ a) (x : V → SpinSpace N) (i : V) (s : ℝ) :
    pick b (Mark.shift x i (pole a) s) = pick b x := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [pick, Mark.shift, pole_apply, hab]
  simp [pick,Mark.shift,hk]

def fixed (a : Fin N) (R : (V → SpinSpace N) → ℝ) : Prop :=
  ∀ x i t, R (Mark.shift x i (pole a) t) = R x

theorem smooth_pin (hf : ContDiff ℝ 1 f) (j i : V) : ContDiff ℝ 1 (Mark.pin f j i) := by
  unfold Mark.pin
  split_ifs
  exacts [hf,contDiff_const]

def stem (J : V → V → ℝ) (f : (V → ℝ) → ℝ) (j i : V) :=
  Wick.flux i (Mark.rate J (Mark.pin f j) i)

theorem smooth_stem (hf : ContDiff ℝ 1 f) (j i : V) : ContDiff ℝ 1 (stem J f j i) :=
  Mark.contDiff_flux (n := 1) i ((smooth_pin hf j i).add
    (ContDiff.sum fun k _ => contDiff_const.mul (smooth_track k j hf)))

theorem track_stem (hf : Continuous f) (i j : V) (x : V → ℝ) :
    track J i j f x = x i * stem J f j i x :=
  Mark.path_eq_flux (Mark.continuous_pin hf j) i x

theorem shell_track (hN : 2 ≤ N.val) (hf : ContDiff ℝ 1 f) (hR : ContDiff ℝ 1 R)
    (hr : fixed a R) (i j : V) :
    shellMean (fun x => track J i j f (pick a x) * R x) =
      track J i j (shellMean (fun x => f (pick a x) * R x)) := by
  let u (k : V) := fun x => stem J f j k (pick a x) * R x
  let v (k : V) := fun x => Mark.pin f j k (pick a x) * R x
  have hu (k) : ContDiff ℝ 1 (u k) := ((smooth_stem hf _ _).comp (smooth_pick a)).mul hR
  have hv (k) : Continuous (v k) := (((smooth_pin hf _ _).comp (smooth_pick a)).mul hR).continuous
  have hd (k : V) (x : V → SpinSpace N) :
      Response.slope (u k) x k (pole a) =
        v k x + ∑ l, J k l * (⟪pole a,x l⟫_ℝ * u l x) := by
    apply Mark.slope_of_shift (hu k)
    let y := pick a x
    have hg := Mark.continuous_rate (J := J) (Mark.continuous_pin hf.continuous j) k
    have h₁ := Wick.hasDerivAt_flux k hg y (y k)
    rw [update_eq_self,← add_zero (y k)] at h₁
    have h₂ := (h₁.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (y k))).mul_const (R x)
    simp only [u, stem, pick_shift, hr x k]
    refine h₂.congr_deriv ?_
    simp only [Mark.rate,mul_one,add_mul,Finset.sum_mul,v,inner_pole]
    refine congrArg (Mark.pin f j k y * R x + ·) (Finset.sum_congr rfl fun l _ => ?_)
    change J k l * track J l j f y * R x = J k l * (y l * (stem J f j l y * R x))
    rw [track_stem hf.continuous]
    ring
  have he : (fun k => shellMean (v k)) = Mark.pin (shellMean (fun x => f (pick a x) * R x)) j := by
    funext k r
    by_cases hk : k = j <;> simp [v,Mark.pin,hk,shellMean]
  have h := Mark.shellMean_eq_path hN (J := J) (pole a) hu hv hd i
  rw [he] at h
  refine Eq.trans (congrArg shellMean (funext fun x => ?_)) h
  rw [track_stem hf.continuous,inner_pole,mul_assoc]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end
