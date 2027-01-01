module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Visit

/-! Use the common sampling visit and its actual wall kernels, uniformly over the position and shape of the observation. -/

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

theorem common_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * A)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q) (hq : (B:ℝ)^(-b) ≤ q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C b B i (F i) (G i)) :
    ∃ D ≥ (1:ℝ), ∀ L : ℝ, ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ,
      ∀ {s : Shape} (x : Data s), Valid A B x → Within B (L * actual w J n) x →
        ∃ h : Fits R (time s₀ ℓ n) A B x,
          ∀ z : Layer R (time s₀ ℓ n) A B x, |reading hν e F G h z| ≤ D^(endpoints s) * q^(marks s) := by
  have hB₀ : (0:ℝ) < B := (sq_nonneg A).trans_lt hB
  have hB₁ : 1 ≤ B := Nat.cast_pos.mp hB₀
  have hq₀ : 0 ≤ q := (Real.rpow_nonneg hB₀.le _).trans hq
  obtain ⟨K,hK,hleg⟩ := legs hν hS hp hQ R hℓ hβ hH hv hw hc
  obtain ⟨D,hD,hd⟩ := reading_bound hν e F G hK ((1+2*(2*C+1)*M)/q) hq₀
  refine ⟨D,hD,fun L => ?_⟩
  have hpack := Wall.visit_chains hν hS hp hℓ hβ hH hv hw hc hB₁ hM hC hU hE L
  have ht := ((Real.tendsto_exp_atTop.comp (Wall.depth_time hw hc inf_le_left s₀ hℓ L)).const_mul_atTop
    R.property).eventually_ge_atTop ((8:ℕ):ℝ)
  filter_upwards [ht,hpack,hleg L] with n hn hm hl s x hx hw'
  have h : Fits R (time s₀ ℓ n) A B x :=
    ⟨hA,hB,hR,hRA,fun i => Wall.radius_ge hn (hw' i).1,hx⟩
  refine ⟨h,fun z => hd h z (fun i => hl (x.1 i).2.1 (hw' (.inl i)).1 (hw' (.inl i)).2 _) ?_⟩
  intro i Y
  have hi := hw' (.inr i)
  rw [Network.Diagram.Lattice.size_last] at hi
  exact (hm _ hi.1 _ hi.2).2 q hq Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
