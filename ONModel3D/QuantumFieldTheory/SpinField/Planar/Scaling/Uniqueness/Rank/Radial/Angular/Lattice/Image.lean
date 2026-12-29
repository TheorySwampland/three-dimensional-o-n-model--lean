module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square

/-! The paired readings extend bilinearly to finite linear combinations.
A common sign on the two replica squares gives an acute family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

theorem image_induction {motive : Output K Δ → Prop}
    (packet : ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
      (P : Packet α μ), motive (P.value K Δ,P.read))
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ c : ℝ, ∀ a, motive a → motive (c • a))
    {x : Output K Δ} (hx : x ∈ Image K Δ α) : motive x := by
  rw [Image] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X,τ,_,m,_,μ,_,P,rfl⟩ := hx
    exact packet P
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | smul c a _ ha => exact smul c a ha

namespace Mesh

variable (r : Mesh ν K Δ α)

theorem pairing (g : Geometry K Δ) {x y : Output K Δ} (hx : x ∈ Image K Δ α)
    (hy : y ∈ Image K Δ α) :
    Tendsto (fun k => evaluation ν (x.2 (r.outside k) * y.2 (r.inside k))) atTop
      (𝓝 ⟪x.1,y.1⟫_ℝ) := by
  let linked := fun a b : Output K Δ =>
    Tendsto (fun k => evaluation ν (a.2 (r.outside k) * b.2 (r.inside k))) atTop
      (𝓝 ⟪a.1,b.1⟫_ℝ)
  refine image_induction (motive := fun a => linked a y) ?_ ?_ ?_ ?_ hx
  · intro X τ hs m hX μ hμ P
    refine image_induction (motive := linked (P.value K Δ,P.read)) ?_ ?_ ?_ ?_ hy
    · intro Y υ ht n hY ρ hρ Q
      exact P.limit Q r g
    · simp only [linked,Prod.snd_zero,Pi.zero_apply,mul_zero,map_zero,Prod.fst_zero,
        inner_zero_right]
      exact tendsto_const_nhds
    · intro a b ha hb
      simp only [linked,Prod.snd_add,Pi.add_apply,mul_add,map_add,Prod.fst_add,inner_add_right]
      exact Tendsto.add ha hb
    · intro c a ha
      change Tendsto (fun k => evaluation ν (P.read (r.outside k) * (c • a.2 (r.inside k))))
        atTop (𝓝 ⟪P.value K Δ,c • a.1⟫_ℝ)
      simp only [mul_smul_comm,map_smul,smul_eq_mul,real_inner_smul_right]
      exact Tendsto.const_mul c ha
  · simp only [linked,Prod.snd_zero,Pi.zero_apply,zero_mul,map_zero,Prod.fst_zero,inner_zero_left]
    exact tendsto_const_nhds
  · intro a b ha hb
    simp only [linked,Prod.snd_add,Pi.add_apply,add_mul,map_add,Prod.fst_add,inner_add_left]
    exact Tendsto.add ha hb
  · intro c a ha
    change Tendsto (fun k => evaluation ν ((c • a.2 (r.outside k)) * y.2 (r.inside k)))
      atTop (𝓝 ⟪c • a.1,y.1⟫_ℝ)
    simp only [smul_mul_assoc,map_smul,smul_eq_mul,real_inner_smul_left]
    exact Tendsto.const_mul c ha

end Mesh

open Neutral.Replica (Square)

def Certified (α : ℝ) (x : Copies K Δ) : Prop :=
  ∃ F : Probe → DoubleAngle, (x,F) ∈ Image K Δ α ∧ ∀ ξ, Square (-(F ξ))

theorem Certified.pair (r : Mesh ν K Δ α) (g : Geometry K Δ) {x y : Copies K Δ}
    (hx : Certified α x) (hy : Certified α y) : 0 ≤ ⟪x,y⟫_ℝ := by
  obtain ⟨F,hF,hf⟩ := hx
  obtain ⟨G,hG,hg⟩ := hy
  refine ge_of_tendsto (r.pairing g hF hG) (Eventually.of_forall fun k => ?_)
  have h := (hf (r.outside k)).mul (hg (r.inside k))
  rw [neg_mul_neg] at h
  exact square r.free h

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
