module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The tested disk and the complement of its container have finite information for every matched state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum truncateRail_le)
variable [TopologicalSpace.SeparableSpace H] {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

theorem finite {P Q : VonNeumannAlgebra H} (h : Head.Nested P Q B Ω)
    (w : Vacuum Ω) (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) :
    FiniteInfo x Q.commutant P := by
  obtain ⟨C,hC⟩ := h.factor w u v
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (w.unit.trans_ne one_ne_zero)⟩
  have hu := (Transfer.admissible (hp.square le_rfl le_rfl) w.unit hx (by positivity)).mono
    w.unit h.outer
  have hd : Apart P Q.commutant := (show Apart Q.commutant P from anti h.inside).symm
  refine UniqueCFT.Entropy.Pulse.Short.finite_of_matrices (C := C*‖z‖) hx h.inner hd ?_
  intro F hf hF
  obtain ⟨a,ha,he⟩ := hC hf hF
  have hv := (Complex.abs_re_le_norm ⟪a,z⟫_ℂ).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
  rw [← he _ _ hx hp] at hv
  simp only [Form.exterior,Read.Mix.value_unit hx] at hv
  linarith only [abs_le.mp hv,Corner.Mix.reading_nonneg F x w.unit,
    Corner.Mix.reading_mono hu w.unit (truncateRail_le Q F)]

local notation "P" => placed (planeNet G.net) s

theorem inside (m : State G y s) (hΩ : ‖G.vacuum‖ = 1)
    (hy : ‖y‖ = 1) (ho : Reading.Ordinary P y G.vacuum κ) (j : Pair P κ c b δ i o)
    (k : Rail.Rings P G.vacuum) (hi : P (envelope κ) ≤ B)
    {r : Cyclic B G.vacuum} {t : Cyclic B.commutant G.vacuum}
    (hx : ‖x‖ = 1) (hp : Quarter.Pairs r t x z 1) :
    Reading.Inside P (envelope κ) x G.vacuum (ball c b) := by
  obtain ⟨l,_⟩ := Local.ladder m j
  have p := Window.paid m hΩ hy ho j
  have hw := UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ
  have hr := k c i b o j.cuts.pos j.cuts.lower j.cuts.upper
  have hl := (m.net.placed m.scale).planar.isotone j.room
  have ht : Head.Nested (P (ball c b)) (P (ball c o)) B G.vacuum :=
    ⟨l.last,hl.trans hi,l.disk,l.hull,l.beyond,l.outer,p.right,hr.1.outer.mono (hl.trans hi)⟩
  exact ⟨(finite ht hw hx hp).mono hx (anti hl) le_rfl,
    (ho.chart.mono (m.net.placed m.scale) hy hΩ j.target.inside).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
