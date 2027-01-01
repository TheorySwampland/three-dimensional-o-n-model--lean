module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Continuous
import Mathlib.Tactic.Positivity

/-! The derivative in an affine source direction is jointly continuous under smooth bounded variations and moving distinct endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

variable (h : Cloud.Route u F ν a q x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    {Y : X → Point 2} {V : X → Point 2 → ℝ} {R : ℝ}

include h hρ

theorem change_continuous (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L)
    (hy : ContinuousOn Y K) (hn : ∀ s ∈ K, Y s ≠ 0)
    (hv : ContDiff ℝ 1 (Function.uncurry V)) (hb : ∀ s ∈ K, ∀ q, |V s q| ≤ R) :
    ContinuousOn (fun s => Tangent.change A φ (intensity d L) (delta d L (V s) 0) L (Y s)) K := by
  let z i s := Lattice.siteAt (F i) (Y s)
  let f i s := Tangent.effect (F i) (a i) (l i) (l i) (z i s)
    (window (intensity d L) i) (window (delta d L (V s) 0) i) L
  refine Lattice.Varying.continuous (u := u) (f := f) ?_ h.setup.large
  intro s hs t ht
  have he : Tendsto (fun i => (F i).position (z i (t i))) u (𝓝 (Y s)) :=
    Lattice.position_limit (F := F) h.setup.top ((hy s hs).tendsto.comp ht)
  have hw : Expansion.Sites u F l l l (fun i => z i (t i)) (fun _ => L) (Y s) L :=
    ⟨.of_forall hρ,.of_forall fun _ => le_rfl,.of_forall fun _ => le_rfl,h.hole,h.hole,he,
      hn s hs,tendsto_const_nhds,(hl.continuous.tendsto _).comp he⟩
  obtain ⟨κ,hκ,B,ha⟩ := Surface.path h.setup.large he (t := 0)
    (ht.mono_right nhdsWithin_le_nhds) tendsto_const_nhds hp hl hv
    ((ht.eventually self_mem_nhdsWithin).mono fun _ hi => hb _ hi)
  exact Tangent.effect_limit h A hw hκ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
