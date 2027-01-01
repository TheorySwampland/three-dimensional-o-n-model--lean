module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Trial.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Sample

/-! Use the actual compact source for the angular continuation. The balance of a trial observation needs only its values on these source tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Trial

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open Scalar (Test generated generators)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open Cap.Window (innerForm outerForm)
open Refined.Dyadic (step)
open Loop.Ratio (radius)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {G : Ground H}
    {c Δ T t : ℝ} {d : Scalar.Law Q c Δ} {z : ℝ × ℝ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T} {x : H}
    {w : ℂ} {b δ i o ρ : ℝ}
local notation "W" => Table.net G z
local notation "X" => Collar.sequence j d hΔ hT
local notation "F" => innerForm W G.vacuum (radius z) (step t) w b i o
local notation "J" => outerForm W G.vacuum (radius z) (step t) w b i o

def cut (d : Scalar.Law Q c Δ) (hT : 1 ≤ T) (n : ℕ) : Test Q c :=
  ⟨Collar.test (3-Δ) T n, (Collar.valid _ (zero_lt_one.trans_le hT).le n).1,
    (Collar.valid _ (zero_lt_one.trans_le hT).le n).2, fun _ h => Collar.support _ _ _ h,
    d.mem (Collar.valid _ (zero_lt_one.trans_le hT).le n)⟩

omit [CompleteSpace H] in
theorem sample (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 1 ≤ T) (n : ℕ) :
    Collar.sequence j d hΔ hT n = Fast.vector j (cut d hT n) := by
  have he : expVector (Collar.finite d.unit hΔ d.regular (zero_lt_one.trans_le hT) n) =
      (cut d hT n).wave :=
    expVector_congr _ _ (reading_ae d.unit _)
  rw [Collar.sequence,Collar.source,fieldSource,Fast.vector,he]

def Fits (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 1 ≤ T) (z : ℝ × ℝ)
    (w : ℂ) (b ρ : ℝ) (D : Test Q c → ℝ) : Prop :=
  Tendsto (fun n => balance ρ (D (cut d hT n))
    (other (Table.net G z (ball w b)) (Collar.sequence j d hΔ hT n) G.vacuum
      (D (cut d hT n)))) atTop (𝓝 0)

theorem on_cut [TopologicalSpace.SeparableSpace H]
    [(generated (generators j c)).HasOrthogonalProjection]
    (r : Echo.Sample G j d hΔ hT x z t)
    (hP : Pair W (radius z) w b δ i o)
    (ha : Select.Aligned (radius z) t (ball w b))
    {D : Test Q c → ℝ} (hd : Regular d D)
    {p : ℂ} {R : ℝ} (he : ∀ a : Test Q c, Away p R a → F (Fast.vector j a) = D a)
    (n : ℕ) :
    F (X n) = D (cut d hT n) ∧
      J (X n) = other (W (ball w b)) (X n) G.vacuum (D (cut d hT n)) := by
  obtain ⟨_,_,_,_,_,hr⟩ := r.record.disk hP.target ha
  have hF : Regular d (F ∘ Fast.vector j) := (hr.extension hP).regular
  have h₁ : F (X n) = D (cut d hT n) := by
    rw [sample]
    exact unique hF hd he _
  have s := r.record.sample
  have m := (s.state.net.placed s.state.scale).planar
  obtain ⟨_,_,_,_,_,h⟩ := s.frame
  obtain ⟨_,hc⟩ := s.sequence_limit.prepare 1 one_pos
  have hi := m.isotone (ball_subset_ball (x := w) hP.cuts.lower.le)
  have ho := m.isotone (ball_subset_ball (x := w) hP.cuts.upper.le)
  exact ⟨h₁,(Passage.pair W w hi ho (h _ s.state.scale).2.vacuum
    (hc.units n) _ _).trans (congrArg (other _ _ _) h₁)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Trial
end
