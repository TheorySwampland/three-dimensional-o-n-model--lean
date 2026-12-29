module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Telescope
import Mathlib.Tactic.Ring

/-! Stop the cutoff at a fixed fraction of the coarse width.
A residual charge paired with an arbitrary bounded function of
the remaining coordinates then costs a vanishing fraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Selection.Observation.Estimate
open scoped Classical

variable {ν : State} {α C H M z d W A P : ℝ} {l m n : ℕ} {i : Site}
    {F : Observable} {I : Type} [Fintype I] {w : I → Site → ℝ}
    {Y : I → Observable} {φ : (I → ℝ) → ℝ}

variable {N : ℕ}

omit [Fintype I] in
theorem Remainder.last (h : Remainder ν α l F d)
    (hH : 0 < H) (hp : Pin H) (g : Growth ν α C)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hz : |Stair.multiplier ν m l z| ≤ 2)
    (hn : 1499 ≤ n) (hnb : n < width m) (hN : width m ≤ N*(n+1))
    (hi : i ∈ box m) (hr : gap 0 i + (n+1)/100 ≤ m)
    (hy : ∀ a, Marker ν l (Y a) M) (hc : Continuous φ)
    (ha : 0 ≤ A) (hφ : ∀ x, |φ x| ≤ A) :
    |z| * projected (combine m l) (cell l F i * (φ ∘ stencil l m w z Y i n)) ≤
      (A*H*Real.sqrt (rate C)*N)*d*factor α n := by
  have hT : Continuous (φ ∘ stencil l m w z Y i n) :=
    hc.comp (stencil_continuous fun a => (hy a).continuous)
  have h₀ : DependsOn (φ ∘ stencil l m w z Y i n)
      (translated (center 0 l i) (box (wallRadius l n)) : Set Site)ᶜ :=
    fun _ _ he => congrArg φ (stencil_outside hl (fun a => (hy a).support) he)
  have hf := visible_continuous l n h.continuous
  let π := freeCube (reference (combine m l))
  have hh : (∫ σ, |cell l (visible l n F) i σ| ∂π.toMeasure) ≤
      H * (d * Single.price ν α l (wallRadius l n)) := by
    have hD := (inside_parent hl hm hi hnb).trans (Cut.box_subset (by
      unfold reference width
      omega : 4 * combine m l ≤ 4 * reference (combine m l)))
    exact (finite_one hH hp (by have := large_radius hl hn; unfold reference width at this; omega :
        1 ≤ wallRadius l n) (IsBoundedObservable.of_continuous hf)
      (h.visible_support hl hn) hD).trans (mul_le_mul_of_nonneg_left (h.visible_mean hl hn) hH.le)
  refine (mul_le_mul_of_nonneg_left (h.project hl hr hT h₀) (abs_nonneg _)).trans ?_
  have hb : (∫ σ, |cell l (visible l n F) i σ| * |(φ ∘ stencil l m w z Y i n) σ|
      ∂π.toMeasure) ≤ H * (d * Single.price ν α l (wallRadius l n)) * A := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (((cell_continuous l hf i).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _)).mul_const A)
      (.of_forall fun σ => mul_le_mul_of_nonneg_left (hφ _) (abs_nonneg _))).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hh ha
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  have hr' := radius_price g hl hz (by omega) hnb
  have hn' : (width m:ℝ) ≤ (N:ℝ)*((n:ℝ)+1) := by exact_mod_cast hN
  have hf' := factor_nonneg α n
  have he : |z| * Single.price ν α l (wallRadius l n) ≤ Real.sqrt (rate C) * N * factor α n := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)+1)
    exact hr'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'
      (Real.sqrt_nonneg _)) hf').trans_eq (by ring))
  have hd : 0 ≤ d := (integral_nonneg fun _ => abs_nonneg _).trans h.mean
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ A*H*d)).trans_eq ?_) <;> ring

open Filter

theorem eliminate (hH : 0 < H) (hp : Pin H) (g : Growth ν α C)
    (I : Type) [Fintype I] (M : ℝ) (hW : 0 ≤ W) (ha : 0 ≤ A)
    (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {z d : ℝ} {i : Site} {F : Observable}
        {Y : I → Observable} {w : I → Site → ℝ} {φ : (I → ℝ) → ℝ},
      1 ≤ l → |Stair.multiplier ν m l z| ≤ 2 → i ∈ box m →
      gap 0 i + (width m/N + 1)/100 ≤ m →
      Remainder ν α l F d → (∀ a, Marker ν l (Y a) M) →
      (∀ a j, j ∈ box m → |w a j| ≤ W/(width m:ℝ)^3) →
      Continuous φ → (∀ x, |φ x| ≤ A) → (∀ x y, |φ x - φ y| ≤ A * ‖x-y‖) →
      |z| * projected (combine m l) (cell l F i * (φ ∘ stencil l m w z Y i 0)) ≤ ε*d := by
  obtain ⟨P,_,hp'⟩ := estimate hH hp g M
  let B := (Fintype.card I:ℝ) * A * P * (2*W)
  let D := A * H * Real.sqrt (rate C) * N
  filter_upwards [eventually_ge_atTop 1,small_cost (C := B) (D := D) g.pos hε N hN]
    with m hm hq l z d i F Y w φ hl hz hi hr hf hy hw hc hb hφ
  obtain ⟨hn,hnb,hb'⟩ := hq
  have hN' : width m ≤ N*(width m/N+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt (width m) (show 0 < N by omega)
    have := Nat.div_add_mod (width m) N
    omega
  have hd : 0 ≤ d := (integral_nonneg fun _ => abs_nonneg _).trans hf.mean
  refine finish (combine m l) (width m/N) (cell l F i) (fun k => φ ∘ stencil l m w z Y i k)
    (cell_continuous l hf.continuous i)
    (fun _ => hc.comp (stencil_continuous fun a => (hy a).continuous))
    hd hb' ?_ (hf.last hH hp g hl hm hz hn hnb hN' hi hr hy hc ha hb)
  intro k hk
  exact hf.increment hp' hl hm hz (hk.trans hnb) hi (by omega) hy hW hw hc ha hφ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
