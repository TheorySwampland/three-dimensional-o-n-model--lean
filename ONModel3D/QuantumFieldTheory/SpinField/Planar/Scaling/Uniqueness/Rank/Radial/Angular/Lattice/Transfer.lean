module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Image

/-! Linear transport of pairs of radial vectors and lattice readings.
Each transform can therefore be checked on one packet at a time. -/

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

theorem transfer (A : Copies K Δ →L[ℝ] Copies K Δ)
    (φ : Probe → Probe) (B : Probe → DoubleAngle)
    (h : ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (P : Packet α μ),
      (A (P.value K Δ),fun ξ => P.read (φ ξ) * B ξ) ∈ Image K Δ α)
    {v : Output K Δ} (hv : v ∈ Image K Δ α) :
    (A v.1,fun ξ => v.2 (φ ξ) * B ξ) ∈ Image K Δ α := by
  refine image_induction (motive := fun w =>
    (A w.1,fun ξ => w.2 (φ ξ) * B ξ) ∈ Image K Δ α) h ?_ ?_ ?_ hv
  · simp only [Prod.fst_zero,map_zero,Prod.snd_zero,Pi.zero_apply,zero_mul]
    exact (Image K Δ α).zero_mem
  · intro a b ha hb
    simp only [Prod.fst_add,map_add,Prod.snd_add,Pi.add_apply,add_mul]
    exact (Image K Δ α).add_mem ha hb
  · intro c a ha
    change (A (c • a.1),fun ξ => (c • a.2 (φ ξ)) * B ξ) ∈ Image K Δ α
    simp only [map_smul,smul_mul_assoc]
    exact (Image K Δ α).smul_mem c ha

theorem Certified.transform (A : Copies K Δ →L[ℝ] Copies K Δ)
    (φ : Probe → Probe) (B : Probe → DoubleAngle)
    (hb : ∀ ξ, Neutral.Replica.Square (B ξ))
    (h : ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (P : Packet α μ),
      (A (P.value K Δ),fun ξ => P.read (φ ξ) * B ξ) ∈ Image K Δ α)
    {x : Copies K Δ} (hx : Certified α x) : Certified α (A x) := by
  obtain ⟨F,hF,hf⟩ := hx
  refine ⟨_,transfer A φ B h hF,fun ξ => ?_⟩
  simpa only [neg_mul] using (hf (φ ξ)).mul (hb ξ)

theorem Certified.transport (r : Mesh ν K Δ α) (g : Geometry K Δ)
    (A : Magnetic K Δ →L[ℝ] Magnetic K Δ) (φ : Probe → Probe)
    (h : ∀ {X : Type} [TopologicalSpace X] (a : Track α X), ∃ b : Track α X,
      b.fee = a.fee ∧ (∀ x, (b.sheet x).value K Δ = A ((a.sheet x).value K Δ)) ∧
      ∀ ξ x, b.read ξ x = a.read (φ ξ) x)
    {x : Copies K Δ} (hx : Certified α x) : Certified α (Double.both A A x) := by
  refine Certified.transform _ φ (fun _ => 1) (fun _ => Neutral.Replica.square_one) ?_ hx
  intro X τ hs m hX μ hμ P
  obtain ⟨a,ha,ha₁,ha₂⟩ := h P.left
  obtain ⟨b,hb,hb₁,hb₂⟩ := h P.right
  let Q : Packet α μ := ⟨a,b,P.weight,P.continuous,P.bounded,by rw [ha,hb]; exact P.integrable⟩
  convert image_mem Q K Δ using 1
  apply Prod.ext
  · change Double.both A A (∫ x, P.atPoint K Δ x ∂μ) = ∫ x, Q.atPoint K Δ x ∂μ
    rw [← (Double.both A A).integral_comp_comm (P.integrable_atPoint r g)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [Packet.atPoint,Q,map_smul,Double.both_simple,ha₁,hb₁]
  · funext ξ
    change P.read (φ ξ) * 1 = Q.read ξ
    simp only [mul_one,Packet.read,Packet.sample,Q,ha₂,hb₂]

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
