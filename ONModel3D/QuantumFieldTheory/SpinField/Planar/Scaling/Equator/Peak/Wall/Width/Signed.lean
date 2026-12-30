module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Stable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Equivalence
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Extend the positive local approximation to every priced signed
reading. This makes the weak factorization on the first plane strong
for any sequence of lattice heights with the prescribed limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Stress.Fixed
open Stress.Fixed.Construction.WallGate (cost_inner)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing
open Thermal.Exclusion.Detection.Positive.Cross (Frame wave stepped previous)
open Thermal.Exclusion.Delete.Exterior (System Motion plate_limit)
open Thermal.Exclusion.Wall.Separation.Patch.Analytic (borel_sub)
open scoped Topology

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {P : Fiber}
    {r p N : ι → ℕ} {X : ι → Observable} {A U b : ℝ} {k : ℕ}

theorem signed_local {C : Frame P l} (h : Local C r p) (ht : Current.BoundedTwist)
    (hr : ∀ᶠ i in l, 2 ≤ r i) (hp : ∀ᶠ i in l, 8*r i < p i)
    (hu : 0 < U) (hx : Priced l r X U) :
    Approximable C (fun i => borel (p i) (X i)) := by
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  intro ε he
  let good (i : ι) := 2 ≤ r i ∧ IsBoundedObservable (X i) ∧
    DependsOn (X i) (box (r i) : Set Site) ∧ prediction (X i) (r i) ≤ U
  have hg : ∀ᶠ i in l, good i := hr.and hx
  choose! Y Z hYZ using fun (i : ι) (hi : good i) =>
    signed_approximation (by have := hi.1; omega : 0 < r i) hi.2.1 hi.2.2.1 hi.2.2.2
      (show 0 < ε/2/D by positivity)
  obtain ⟨y,hy⟩ := h Y (U+1) (by positivity)
    (hg.mono fun i hi => (hYZ i hi).1) (ε/4) (by positivity)
  obtain ⟨z,hz⟩ := h Z (U+1) (by positivity)
    (hg.mono fun i hi => (hYZ i hi).2.1) (ε/4) (by positivity)
  refine ⟨y-z,?_⟩
  filter_upwards [hg,hp,hy,hz] with i hi hpi hyi hzi
  obtain ⟨hY,hZ,hprice⟩ := hYZ i hi
  have hYb := IsBoundedObservable.of_continuous (Y i).continuous
  have hZb := IsBoundedObservable.of_continuous (Z i).continuous
  have hb := hi.2.1.sub (hYb.sub hZb)
  have hs : DependsOn (X i - (⇑(Y i) - ⇑(Z i))) (box (r i) : Set Site) :=
    fun _ _ he => congrArg₂ (· - ·) (hi.2.2.1 he) (congrArg₂ (· - ·) (hY.1 he) (hZ.1 he))
  have hi₀ : 0 < r i := by have := hi.1; omega
  have h₁ : dist (borel (p i) (X i)) (wave (p i) (Y i) - wave (p i) (Z i)) ≤ ε/2 := by
    rw [dist_eq_norm,← borel_wave,← borel_wave,← borel_sub hYb hZb,
      ← borel_sub hi.2.1 (hYb.sub hZb),borel_norm hb hs (by omega)]
    exact (Shell.mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi
      hi₀ hD (hd _ hi.1) hb hs hpi).trans
        ((mul_le_mul_of_nonneg_left hprice hD.le).trans_eq (mul_div_cancel₀ _ hD.ne'))
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ ?_).trans_eq (add_halves ε))
  rw [map_sub,dist_eq_norm,sub_sub_sub_comm]
  rw [dist_eq_norm] at hyi hzi
  exact (norm_sub_le ..).trans ((add_le_add hyi hzi).trans_eq (by ring))

variable [CompleteSpace P.E] {C : Frame P (u : Filter ι)} {S : Motion P}

/-- The full reflected reading is represented on the terminal plane. -/
theorem strong_factor (h : System C S N k A) (ht : Current.BoundedTwist)
    (hn : Tendsto N u atTop) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b)) (hu : 0 < U)
    (hx : Priced ↑u r X U) :
    ∃ x : P.E, ‖x‖ ≤ A*U ∧ ∀ p : ι → ℕ,
      Tendsto (fun i => (p i:ℝ)/N i) u (𝓝 (factor k*b)) →
      Tendsto (fun i => dist (borel (p i) (X i)) (C.lift i (S.terminal (factor k*b) x)))
        u (𝓝 0) := by
  have hr₂ : ∀ᶠ i in u, 2 ≤ r i := by
    filter_upwards [stepped hb (previous hn hb hr)] with i hi
    omega
  have hp : ∀ᶠ i in u, 8*r i < distance (r i) k := by
    filter_upwards [hr₂] with i hi
    have := Nat.mul_le_mul_right (2*r i) (Nat.pow_le_pow_right (by decide : 0 < 2) h.start)
    unfold distance
    omega
  obtain ⟨x,hx',hproj⟩ := (h.exterior _ hb _ hr _ (plate_limit hr k)).factor ht hr₂ hp
    (S.terminal_injective (mul_pos (factor_pos _) hb)) h.price.le hu hx
  have hs := hproj.strong (signed_local (h.pure _ hb _ hr) ht hr₂ hp hu hx)
  refine ⟨x,hx',fun p hq => ?_⟩
  have h₉ : 9*b < factor k*b := mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by norm_num [factor] : 9 < factor 3) (factor_mono h.start)) hb
  have hclose := Thermal.Exclusion.Delete.Exterior.Motion.stable ht hn hb h₉ hr hq
    (plate_limit hr k) hu hx
  have hlim := hclose.add hs
  rw [add_zero] at hlim
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
