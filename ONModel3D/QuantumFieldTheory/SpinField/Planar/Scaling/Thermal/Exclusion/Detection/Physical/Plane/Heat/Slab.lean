module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Finite

/-! Realize the forecast of an arbitrary priced bounded reading on
one side of a plane at any fixed positive distance. Its transverse
extent can exceed the distance by an arbitrary fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Cross.Plane (State embed heat evolve)
open Detection.Mixing (Approximable Projection Advances transition transition_bound
  transition_embed_pow)
open scoped Topology InnerProductSpace

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
  {p q r n : ι → ℕ} {C : Frame P l} {V X Y : ι → Space} {B : ℝ} {x y : P.E}

open Stress.Fixed (Observable IsBoundedObservable prediction)
open Detection.Mixing (borel borel_pow borel_zero RegularHeat pull factor distance)
open Delete.Exterior (time_order radius_limit plate_limit)
open Thermal.Dose.Transport.Physical.Sample (Strong approximate_signed)

/-- Physical heat on a frame, and compactness at one distant plane. -/
structure Regular (C : Frame P l) (n : ι → ℕ) : Prop where
  measured : OnPlane C
  grows : Tendsto n l atTop
  far : ∀ s > (0:ℝ), Detection.Mixing.Local C (fun i => ⌊s*n i⌋₊)
    (fun i => distance ⌊s*n i⌋₊ 4)
  all : ∀ s > (0:ℝ), ∀ q : ι → ℕ, Tendsto (fun i => (q i:ℝ)/n i) l (𝓝 s) →
    Preserves C q

variable [CompleteSpace P.E] {κ : Type*} {L : Ultrafilter κ} {j : κ → ι}

theorem Regular.pullback (h : Regular C n) (hr : RegularHeat P)
    (hj : Tendsto j (L : Filter κ) l) : Regular (pull C hj) (n ∘ j) where
  measured i := h.measured (j i)
  grows := h.grows.comp hj
  far s hs := (h.far s hs).pullback hr h.grows hj
  all s hs q hq x := by
    have ht := radius_limit h.grows hs
    obtain ⟨y,hy⟩ := h.all _ hs _ ht x
    exact ⟨y,Delete.Exterior.Motion.change_time (hy.pullback hj) (h.grows.comp hj) hs
      (ht.comp hj) hq⟩

omit [CompleteSpace P.E] in
theorem in_plane {Z : Observable} (hZ : IsBoundedObservable Z) (k : ℕ) :
    ∃ a, borel k Z = embed a := by
  refine ⟨⟨_,mem_lpMeas_iff_aestronglyMeasurable.mpr ?_⟩,rfl⟩
  exact ⟨_,stronglyMeasurable_condExp,borel_zero hZ k⟩

omit [CompleteSpace P.E] in
theorem dyadic {s t : ℝ} (hn : Tendsto n l atTop) (ht : 0 < t)
    (hp : Tendsto (fun i => (p i:ℝ)/n i) l (𝓝 s))
    (hq : Tendsto (fun i => (q i:ℝ)/n i) l (𝓝 t)) :
    ∃ k : ℕ, ∀ᶠ i in l, p i ≤ 2^k * q i := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (s/t) (by norm_num : 1 < (2:ℝ))
  have hv : Tendsto (fun i => (↑(2^k*q i:ℕ):ℝ)/n i) l (𝓝 ((2:ℝ)^k*t)) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc] using
      hq.const_mul ((2:ℝ)^k)
  exact ⟨k,(time_order hn hp hv ((div_lt_iff₀ ht).mp hk)).1.mono fun _ hi => hi.le⟩

variable {F : Frame P (U : Filter ι)} {Z : ι → Observable} {s t A : ℝ}

theorem Regular.slab (h : Regular F n) (ht : 0 < t)
    (hq : Tendsto (fun i => (q i:ℝ)/n i) U (𝓝 t))
    (hB : 0 ≤ B) (hb : ∀ᶠ i in U, ‖borel 0 (Z i)‖ ≤ B)
    (hs : 0 < s) (ha : 0 < A)
    (hz : ∀ᶠ i in U, IsBoundedObservable (Z i) ∧
      DependsOn (Z i) (Stiffness.Markov.lower 2 0) ∧
      DependsOn (Z i) (box (⌊s*n i⌋₊-1) : Set Site) ∧ prediction (Z i) ⌊s*n i⌋₊ ≤ A) :
    ∃ y, Strong F (fun i => borel (q i) (Z i)) y := by
  let r (i) := ⌊s*n i⌋₊
  let p (i) := distance (r i) 4
  have hr : ∀ᶠ i in U, 0 < r i ∧ r i ≤ p i := by
    filter_upwards [((tendsto_nat_floor_mul_atTop _ hs).comp h.grows).eventually_gt_atTop 0]
      with i hi
    refine ⟨hi,?_⟩
    unfold p distance
    omega
  have ht' := plate_limit (radius_limit h.grows hs) 4
  have ha' : Approximable F (fun i => (transition^(p i)) (borel 0 (Z i))) := by
    have hm := approximate_signed (h.far _ hs) hr ha
      (hz.mono fun _ hi => ⟨hi.1,hi.2.2⟩)
    intro ε he
    obtain ⟨x,hx⟩ := hm _ he
    refine ⟨x,?_⟩
    filter_upwards [hx,hz] with i hi hi'
    rw [← borel_pow hi'.1 (p := 0) (by simpa only [Nat.cast_zero] using hi'.2.1),zero_add]
    exact hi
  obtain ⟨k,hk⟩ := dyadic h.grows ht ht' hq
  obtain ⟨y,hy⟩ := before h.measured (hz.mono fun _ hi => in_plane hi.1 0) hB hb
    (h.all _ (mul_pos (Detection.Mixing.factor_pos 4) hs) _ ht') ha' (h.all _ ht _ hq) k hk
  refine ⟨y,hy.congr' ?_⟩
  filter_upwards [hz] with i hi
  rw [← borel_pow hi.1 (p := 0) (by simpa only [Nat.cast_zero] using hi.2.1),zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
