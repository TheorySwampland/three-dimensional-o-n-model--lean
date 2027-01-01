module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Total

/-! Each side of a selected disk admits self-adjoint physical
approximants on every strictly larger side, with convergent quarter
vectors and exact vacuum rows on preserving preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image

open Set Filter Metric
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open Cap.Window (Atoms Measurement read edge Plan Series ring)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {G : Ground H} {U : Motion H}
    {K : Submodule ℂ H} {B : VonNeumannAlgebra H} {E T : Set ℂ}
    {q κ t s r b δ i o : ℝ} {c : ℂ} {N : ℕ} {d : ℕ → ℝ}

open UniqueCFT.Geometry.Wedge (conjugate_commutant)
open Cap.Reservoir (Charts)
open Cap.Window (innerForm outerForm)
open Cap.Gap (restrict restrict_le preserves)
open UniqueCFT.Entropy.PulseWord.Algebra (Apart vacuum)
local notation "P" => placed (planeNet G.net) s
local notation "E₀" => ball c b

def Present (K : Submodule ℂ H) [K.HasOrthogonalProjection] (B : VonNeumannAlgebra H)
    (Ω : H) (F : H → ℝ) : Prop :=
  ∀ (u : Cyclic B Ω) (v : Cyclic B.commutant Ω), ∃ w Z, Represents (restrict B K) u v F w Z

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem pair (f : Charts P G.vacuum U K q) (d : Gap.Sector P G.vacuum U K q)
    (k : Rail.Rings P G.vacuum) (g : Read.Dyadic.Detects P G.vacuum) (m : State G x s)
    (hx : ‖x‖ = 1) (ho : Reading.Ordinary P x G.vacuum κ) (j : Pair P κ c b δ i o)
    (ht : 0 < t) (h : Select.Aligned κ t E₀) :
    (∀ r > o, Present K (P (ball c r)) G.vacuum (innerForm P G.vacuum κ (step t) c b i o)) ∧
    (∀ r < i, Present K (P (ball c r)).commutant G.vacuum (outerForm P G.vacuum κ (step t) c b i o)) := by
  obtain ⟨l,hc⟩ := Local.ladder m j
  have p := Window.paid m f.vacuum hx ho j
  have w := UniqueCFT.Entropy.PulseWord.Algebra.vacuum f.vacuum
  have ht' := k c i b o j.cuts.pos j.cuts.lower j.cuts.upper
  have hu (E) : conjugate U (P E).commutant = (P E).commutant := by
    rw [← conjugate_commutant,f.motion]
  constructor
  · intro r hr u v
    have ha := (d.affine m f.vacuum hx ho j g ht h (preserves (P (ball c r)) K)).1
      r hr (restrict_le _ _)
    obtain ⟨_,hh⟩ := Plate.total f (Window.inner_room f.seamless i c hr) u v (f.motion _)
      g m hx ho j ht h l p (f.seamless.planar.isotone (ball_subset_ball hr.le))
      (f.seamless.planar.isotone (empty_subset _)) (f.seamless.planar.locality (by simp))
      ht'.1 (f.motion _) (f.motion _) (f.motion _) d.vacuum (restrict_le _ _) (preserves _ _) ha
    exact hh.represent
  intro r hr u v
  have ha := (d.affine m f.vacuum hx ho j g ht h (preserves (P (ball c r)).commutant K)).2
    r hr (restrict_le _ _)
  have he : Apart (P ∅) (P E₀).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact f.seamless.planar.isotone (empty_subset _)
  obtain ⟨_,hh⟩ := Plate.total f (Window.outer_room f.seamless o c hr) u v (hu _)
    g m hx ho j ht h (l.dual w hc) (Local.paid_opposite l.first l.last f.vacuum p)
    (anti (f.seamless.planar.isotone (ball_subset_ball hr.le)))
    (f.seamless.planar.locality (by simp)) he ht'.2 (hu _) (hu _) (hu _)
    d.vacuum (restrict_le _ _) (preserves _ _) ha
  exact hh.represent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image
end
