module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Profile
public import StressTensor.Conservation.Packet.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-!
# Conservation across a reflection plane

Place one current before the plane and all other insertions behind it.
The divergence is a limit of differences of single current words. Its
square is a mixed difference of the two-current function, which is
transverse. The divergence therefore vanishes against every word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open ScalarCurrentKernel (transform dimension)
open Stress.Conservation (frame_twice frame_time)
open StressTensor.Conservation.Packet (rectangle_limit)
open Matrix
open scoped Matrix ContDiff

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Point 2} {y : Config 2 n}

/-- The divergence of the current in the first slot. -/
def divergence (G : Mixed) (l : Fin n → Label) (x : Point 2) (y : Config 2 n) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun u => G (n + 1) (Fin.cons (vector i) l) (Fin.cons u y)) x (axis i)

theorem head_differentiable (hG : IsVectorKernel G Δ) (L : Fin (n + 1) → Label)
    (h : Injective (Fin.cons x y : Config 2 (n + 1))) :
    DifferentiableAt ℝ (fun u : Point 2 => G (n + 1) L (Fin.cons u y)) x := by
  have hs := (hG.primary.smooth (n + 1) L).contDiffAt
    ((Stress.Fixed.Construction.isOpen_injective_config (n + 1)).mem_nhds h)
  have hc : DifferentiableAt ℝ (fun u : Point 2 => (Fin.cons u y : Config 2 (n + 1))) x := by
    refine differentiableAt_pi.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact differentiableAt_id
    · simp only [Fin.cons_succ]
      exact differentiableAt_const _
  exact (hs.differentiableAt (by simp)).comp x hc

theorem turn_line (x : Point 2) (i : Fin 3) (t : ℝ) :
    turnTime.mulVec (x + t • (axis i : Point 2)) =
      turnTime.mulVec x + t • turnTime.mulVec (axis i) := by
  rw [mulVec_add, mulVec_smul]

/-- One current with the reflected polarization at a reflected point. -/
def currentWord (i : Fin 3) (p : Point 2) (hp : p 0 < 0) : MixedWord where
  length := 1
  label := ![.inr ((), turnTime.mulVec (axis i))]
  point := ![turnTime.mulVec p]
  distinct := injective_of_subsingleton _
  positive k := by
    have hf : turnTime.mulVec p 0 = -p 0 := frame_time p
    fin_cases k
    change 0 < turnTime.mulVec p 0
    rw [hf]
    exact neg_pos.mpr hp

/-- Move along a coordinate as long as the plane is not crossed. -/
def moving (x : Point 2) (hx : x 0 < 0) (t : ℝ) (i : Fin 3) : MixedWord :=
  if h : (x + t • (axis i : Point 2)) 0 < 0 then currentWord i _ h else currentWord i x hx

theorem moving_eq (hx : x 0 < 0) {t : ℝ} {i : Fin 3} (h : (x + t • (axis i : Point 2)) 0 < 0) :
    moving x hx t i = currentWord i _ h := dite_eq_left h

theorem append_one {α : Type} {m : ℕ} (a : α) (f : Fin m → α) :
    Fin.append ![a] f = (Fin.cons a f : Fin (m + 1) → α) ∘ finCongr (Nat.add_comm 1 m) := by
  funext k
  cases k using Fin.addCases with
  | left k =>
    rw [Fin.append_left]
    fin_cases k
    rfl
  | right k =>
    have hk : finCongr (Nat.add_comm 1 m) (Fin.natAdd 1 k) = k.succ := by
      apply Fin.ext
      simp
    rw [Fin.append_right, Function.comp_apply, hk, Fin.cons_succ]

theorem paired_current (hG : IsVectorKernel G Δ) (i : Fin 3) {p : Point 2} (hp : p 0 < 0)
    (w : MixedWord) : paired G (currentWord i p hp) w =
      G (w.length + 1) (Fin.cons (vector i) w.label) (Fin.cons p w.point) := by
  have hd : Injective (Fin.cons p w.point : Config 2 (w.length + 1)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, w.distinct⟩
    rintro ⟨j, hj⟩
    have := w.positive j
    rw [hj] at this
    exact this.not_gt hp
  have hr := reindex_word hG (Fin.cons (vector i) w.label) hd (finCongr (Nat.add_comm 1 w.length))
  refine Eq.trans ?_ hr
  have h₁ : (transform turnTime ∘ (currentWord i p hp).label : Fin 1 → Label) = ![vector i] := by
    funext k
    fin_cases k
    exact turn_label (vector i)
  have h₂ : (turnTime.mulVec ∘ (currentWord i p hp).point : Fin 1 → Point 2) = ![p] := by
    funext k
    fin_cases k
    exact frame_twice p
  exact congrArg₂ (fun a b => G (1 + w.length) a b)
    ((congrArg (fun q : Fin 1 → Label => Fin.append q w.label) h₁).trans (append_one _ _))
    ((congrArg (fun q : Fin 1 → Point 2 => Fin.append q w.point) h₂).trans (append_one _ _))

theorem paired_two (hG : IsVectorKernel G Δ) (i j : Fin 3) {p q : Point 2} (hp : p 0 < 0)
    (hq : q 0 < 0) : paired G (currentWord i p hp) (currentWord j q hq) =
      transverse G * profile (turnTime.mulVec (axis j)) (p - turnTime.mulVec q) i := by
  have hne : p ≠ turnTime.mulVec q := by
    intro h
    have hf : turnTime.mulVec q 0 = -q 0 := frame_time q
    rw [h, hf] at hp
    linarith
  rw [paired_current hG, ← two_profile hG hne]
  refine congrArg₂ (fun a b => G 2 a b) ?_ ?_ <;>
    · funext k
      fin_cases k <;> rfl

theorem moving_eventually (hx : x 0 < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin 3, (x + t • (axis i : Point 2)) 0 < 0 := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous fun t : ℝ => (x + t • (axis i : Point 2)) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  exact hc.continuousAt.eventually_lt_const (by simpa using hx)

/-- The two-current form of two displaced divergences. -/
def surface (T : ℝ) (x : Point 2) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, T * profile (turnTime.mulVec (axis j))
    (x + p.1 • axis i - turnTime.mulVec (x + p.2 • axis j)) i

theorem surface_limit (T : ℝ) (hx : x 0 < 0) :
    Tendsto (fun h : ℝ => (surface T x (h, h) - surface T x (0, h) -
      (surface T x (h, 0) - surface T x (0, 0))) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hne : x - turnTime.mulVec x ≠ 0 := by
    intro h
    have hf : turnTime.mulVec x 0 = -x 0 := frame_time x
    have := congrFun h 0
    rw [Pi.sub_apply, hf, Pi.zero_apply] at this
    linarith
  refine rectangle_limit ?_ ?_
  · refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => contDiffAt_const.mul ?_
    have hm : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => x + p.1 • (axis i : Point 2) -
        turnTime.mulVec (x + p.2 • axis j)) (0, 0) := by
      simp only [turn_line]
      fun_prop
    refine ContDiffAt.comp (g := fun q => profile (turnTime.mulVec (axis j)) q i) (0, 0) ?_ hm
    simp only [zero_smul, add_zero]
    exact profile_smooth hne _ i (m := 2)
  · have hd (j : Fin 3) : ∀ᶠ t in 𝓝 (0 : ℝ), x - turnTime.mulVec (x + t • axis j) ≠ 0 := by
      have hc : Continuous fun t : ℝ => x - turnTime.mulVec (x + t • (axis j : Point 2)) := by
        simp only [turn_line]
        fun_prop
      exact hc.continuousAt.eventually_ne (by simpa using hne)
    filter_upwards [eventually_all.mpr hd] with t ht
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        (line_derivative ((profile_smooth (ht j) (turnTime.mulVec (axis j)) i
          (m := 1)).differentiableAt (by norm_num)) i).const_mul T
    simp only [← Finset.mul_sum, profile_divergence (ht _), mul_zero, Finset.sum_const_zero] at hs
    refine hs.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [surface, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [add_sub_right_comm]

/-- The divergence vanishes if all other insertions lie across a plane. -/
theorem plane_conserved (hG : IsVectorKernel G Δ) (l : Fin n → Label) (hx : x 0 < 0)
    (hy : Injective y) (hp : ∀ j, 0 < y j 0) : divergence G l x y = 0 := by
  let w : MixedWord := ⟨n, l, y, hy, hp⟩
  have hd : Injective (Fin.cons x y : Config 2 (n + 1)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hy⟩
    rintro ⟨j, hj⟩
    have := hp j
    rw [hj] at this
    exact this.not_gt hx
  have hev := (moving_eventually hx).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₀ (i : Fin 3) : (x + (0 : ℝ) • (axis i : Point 2)) 0 < 0 := by simpa using hx
  have ht {t : ℝ} (h : ∀ i : Fin 3, (x + t • (axis i : Point 2)) 0 < 0) :
      total G (moving x hx t) w = ∑ i : Fin 3, G (n + 1) (Fin.cons (vector i) l)
        (Fin.cons (x + t • axis i) y) :=
    Finset.sum_congr rfl fun i _ => by rw [moving_eq hx (h i), paired_current hG]
  have hc {s t : ℝ} (h : ∀ i : Fin 3, (x + s • (axis i : Point 2)) 0 < 0)
      (h' : ∀ i : Fin 3, (x + t • (axis i : Point 2)) 0 < 0) :
      cross G (moving x hx s) (moving x hx t) = surface (transverse G) x (s, t) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [moving_eq hx (h i), moving_eq hx (h' j), paired_two hG]
  refine derivative_zero hG (moving x hx) w ?_ ?_
  · have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      line_derivative (head_differentiable hG (Fin.cons (vector i) l) hd) i
    refine hs.tendsto_slope_zero_right.congr' ?_
    filter_upwards [hev] with t h
    rw [ht h, ht h₀, zero_add, smul_eq_mul, inv_mul_eq_div]
  · refine (surface_limit (transverse G) hx).congr' ?_
    filter_upwards [hev] with t h
    rw [hc h h, hc h₀ h, hc h h₀, hc h₀ h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
