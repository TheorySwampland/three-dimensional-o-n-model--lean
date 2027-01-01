module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Point

/-! A bounded multiplier and the prediction estimate hold on the same visit, with one set of constants for every drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring

structure Series {T : ℝ} {x : Data s} (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d))
    (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer) (h : Fits R T A B x) (K L D q : ℝ) : Prop where
  leg_bound : ∀ i : Leg s, Local ν (box (exitAt R T B x (.inl i)))
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val K
  treatment : ∀ i : Chain s, ∀ j ≤ s.2.2 i, let r := B^j * entry R T B x (.inr i)
      Treated ν e (F r) (G r) L
  estimate : ∀ z : Layer R T A B x, |reading hν e F G h z| ≤ D^endpoints s * q^marks s

theorem series (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * A)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q) (hq : (B:ℝ)^(-b) ≤ q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C b B i (F i) (G i))
    {L : ℝ} (htemplate : ∀ᶠ k in atTop, ‖(channel e ν (F k) (G k))⁻¹ʳ‖ ≤ 2 →
      Treated ν e (F k) (G k) L) :
    ∃ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∀ E : ℝ, ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ,
      ∀ {s : Shape} (x : Data s), Valid A B x → Within B (E * actual w J n) x →
        ∃ h : Fits R (time s₀ ℓ n) A B x, Series hν e F G h K L D q := by
  have hB₁ : 0 < B := Nat.cast_pos.mp ((sq_nonneg A).trans_lt hB)
  obtain ⟨K,hK,hh⟩ := point_local hν R hR
  obtain ⟨D,hD,hd⟩ := common_reading hν hS hp hQ hℓ hβ hH hv hw hc hA hB hR hRA hM hC hU hq hE
  obtain ⟨r,hr⟩ := eventually_atTop.mp htemplate
  refine ⟨D,hD,K,hK,fun E => ?_⟩
  have hpack := Wall.visit_chains hν hS hp hℓ hβ hH hv hw hc hB₁ hM hC hU hE E
  have ht := ((Real.tendsto_exp_atTop.comp (Wall.depth_time hw hc inf_le_left s₀ hℓ E)).const_mul_atTop
    R.property).eventually_ge_atTop (r:ℝ)
  filter_upwards [ht,hpack,hd E] with n hn hm hl s x hx hw'
  obtain ⟨h,hh'⟩ := hl x hx hw'
  refine ⟨h,hh h,?_,hh'⟩
  intro i j hj
  have hi := hw' (.inr i)
  rw [Network.Diagram.Lattice.size_last] at hi
  exact hr _ ((Wall.radius_ge hn hi.1).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hB₁)))
    ((hm _ hi.1 _ hi.2).1 j hj).inverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
