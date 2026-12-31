module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Marginal
import Mathlib.Tactic.Positivity

/-! Limits of signed readings at an increasing panel radius. Every
eventual local price holds for the very same limiting functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Actual.Reverse (Cost lift_lift)

def sample (F : ∀ i, Actual.Reverse.Row A (s i)) (n : ℕ) (i : I) : Actual.Reverse.Row A n :=
  if h : n ≤ s i then (F i).comp (lift h) else 0

variable {F : ∀ i, Actual.Reverse.Row A (s i)} {G : Family A}

def Reads (l : Filter I) (F : ∀ i, Actual.Reverse.Row A (s i)) (G : Family A) :=
  ∀ n (f : Test A n), Tendsto (fun i => sample F n i f) l (𝓝 (G n f))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sample_apply (F : ∀ i, Actual.Reverse.Row A (s i)) {i : I} (hi : n ≤ s i) (f : Test A n) :
    sample F n i f = F i (lift hi f) := by
  rw [sample,dite_eq_left hi,LinearMap.comp_apply]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Reads.linked [l.NeBot] (hg : Reads l F G) (hs : Tendsto s l atTop) : Linked G := by
  intro r n hn f
  refine tendsto_nhds_unique (hg n (lift hn f)) ((hg r f).congr' ?_)
  filter_upwards [hs.eventually (eventually_ge_atTop n)] with i hi
  rw [sample_apply F (hn.trans hi),sample_apply F hi,lift_lift]

omit [Nonempty A] in
theorem Reads.rate [l.NeBot] (hg : Reads l F G) (hs : Tendsto s l atTop)
    (h : Base l p q) (hk' : 0 < k) (hb : ∀ᶠ i in l, Cost (p i) k a C (F i)) :
    Rate q k a C G := by
  intro n f
  have ht := h.norm hk' (f := fun _ => f) (g := f) fun _ => tendsto_const_nhds
  refine le_of_tendsto_of_tendsto ((hg n f).abs) (ht.const_mul (C * (1+(n:ℝ))^a)) ?_
  filter_upwards [hb,hs.eventually (eventually_ge_atTop n)] with i hi hi'
  rw [sample_apply F hi']
  exact hi.bound n hi' f

omit [Nonempty A] in
theorem rows (hs : Tendsto s U atTop) (h : Base U p q) (hk' : 0 < k)
    (hb : ∀ᶠ i in U, Cost (p i) k a C (F i)) :
    ∃ G : Family A, Reads U F G := by
  have hh (n : ℕ) (f : Test A n) : ∃ b, Tendsto (fun i => sample F n i f) U (𝓝 b) := by
    have ht := h.norm hk' (f := fun _ => f) (g := f) fun _ => tendsto_const_nhds
    refine bounded_by_limit ?_ (ht.const_mul (C * (1+(n:ℝ))^a))
    filter_upwards [hb,hs.eventually (eventually_ge_atTop n)] with i hi hi'
    rw [sample_apply F hi']
    exact hi.bound n hi' f
  choose g hg using hh
  let G (n : ℕ) : Actual.Reverse.Row A n := {
    toFun := g n
    map_add' f z := tendsto_nhds_unique (hg _ _) (by
      simp only [map_add]
      exact (hg _ f).add (hg _ z))
    map_smul' b f := tendsto_nhds_unique (hg _ _) (by
      simp only [map_smul,RingHom.id_apply]
      exact (hg _ f).const_smul b) }
  exact ⟨G,hg⟩

def Realizes (l : Filter I) (F : ∀ i, Actual.Reverse.Row A (s i)) (g : Module.Dual ℝ (regular hk)) :=
  ∀ n (f : Test A n), Tendsto (fun i => sample F n i f) l (𝓝 (g (inject hk n f)))

theorem functional (hk : K.push q = q) (hs : Tendsto s U atTop) (h : Base U p q)
    (hk' : 2 ≤ k) (hb : ∀ᶠ i in U, Cost (p i) k a C (F i)) :
    ∃ g : Module.Dual ℝ (regular hk), Realizes U F g ∧
      ∀ B, (∀ᶠ i in U, Cost (p i) k a B (F i)) →
      ∀ x, |g x| ≤ B * Moment.size hk a k x.val := by
  have hk₀ : 0 < k := by omega
  obtain ⟨G,hg⟩ := rows hs h hk₀ hb
  have ht := sums hk hk' (hg.rate hs h hk₀ hb)
  refine ⟨extend hk ht,fun n f => ?_,fun B hB => extend_le hk ht hk' (hg.rate hs h hk₀ hB)⟩
  rw [extend_inject hk ht (hg.linked hs)]
  exact hg n f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
