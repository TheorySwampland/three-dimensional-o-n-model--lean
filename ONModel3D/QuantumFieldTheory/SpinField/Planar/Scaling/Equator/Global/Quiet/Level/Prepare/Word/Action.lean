module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach.Band

/-! Bounded readings of the half plane. Besides the two endpoint
multipliers, a rotated reading is measurable in every open sector that
contains its ray, allowing either boundary ray. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Recovery.Plane (space Realization)
open Recovery.Plane.Embedding (j)
open Recovery.Strong.Magnetic (info)
open Equator.Loop.Time
open Light.Plane (nested_le)
open UniqueCFT.Modular.Inclusion (Kinematics)
open Selection.Letter.Packet.Field.Plane (zeroRecord_le)
open scoped Topology

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2}

/-- The data needed at a single angle of a word. -/
structure TraceAction (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (c : ℝ) (X : Field 2 → ℝ) : Prop where
  measurable : Measurable X
  bound : ∀ w, |X w| ≤ c
  inside : ∀ a b : ℝ, 0 ≤ a → b ∈ Ioo 0 Real.pi → a + b ≤ Real.pi →
    AEStronglyMeasurable[info (tiltSector b)] (X ∘ tiltField a) Q.toMeasure
  lower : Multiplier M j c X
  upper : Multiplier M.commutant j c (X ∘ tiltField Real.pi)

namespace TraceAction

variable {M : VonNeumannAlgebra H} {J : space Q →ₗᵢ[ℂ] H} {c d : ℝ} {X Y : Field 2 → ℝ}

theorem nonneg (h : TraceAction M J c X) : 0 ≤ c := (abs_nonneg _).trans (h.bound 0)

theorem zero (M : VonNeumannAlgebra H) (J : space Q →ₗᵢ[ℂ] H) :
    TraceAction M J 0 (fun _ => 0) :=
  ⟨measurable_const,fun _ => (abs_zero).le,fun _ _ _ _ _ => aestronglyMeasurable_const,
    Multiplier.zero _ _,Multiplier.zero _ _⟩

theorem add (h : TraceAction M J c X) (h' : TraceAction M J d Y) :
    TraceAction M J (c+d) (fun w => X w + Y w) :=
  ⟨h.measurable.add h'.measurable,
    fun w => (abs_add_le _ _).trans (add_le_add (h.bound w) (h'.bound w)),
    fun a b ha hb hab => (h.inside a b ha hb hab).add (h'.inside a b ha hb hab),
    h.lower.add h'.lower,h.upper.add h'.upper⟩

theorem smul (r : ℝ) (h : TraceAction M J c X) :
    TraceAction M J (|r| * c) (fun w => r * X w) :=
  ⟨h.measurable.const_mul _,
    fun w => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h.bound w) (abs_nonneg _)),
    fun a b ha hb hab => (h.inside a b ha hb hab).const_mul r,h.lower.smul r,h.upper.smul r⟩

theorem sum {ι : Type*} (s : Finset ι) {V : ι → Field 2 → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, TraceAction M J (b i) (V i)) :
    TraceAction M J (∑ i ∈ s, b i) (fun w => ∑ i ∈ s, V i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero M J
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end TraceAction
end

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "htU" => ht.mono_left hu
local notation "P₀" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem trace_action (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M} {ψ : Plane → ℝ} {X : Field 2 → ℝ}
    (w : SlabReading hm ψ X) (hs : ∀ q ∈ tsupport ψ, 0 < q 1)
    {f : ℝ → ℝ} {k c : ℝ} (hf : Continuous f) (hk : 0 < k) (hc : 0 < c)
    (hlip : ∀ y x, |f y - f x| ≤ k * |y - x|) (hb : ∀ x, |f x| ≤ c) :
    TraceAction ((P₀).net.cut 0) j₀ c (f ∘ X) := by
  obtain ⟨h₀,h₁⟩ := slab_endpoints r hν hS ha hl hn hu hv ht he hp hQ K w hs hf hk hc hlip hb
  exact ⟨hf.measurable.comp (w.measurable.mono zeroRecord_le le_rfl),fun _ => hb _,
    fun _ _ h₁' h₂' h₃' => hf.comp_aestronglyMeasurable (w.inside hν hS hp hQ hs h₁' h₂' h₃'),h₀,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
