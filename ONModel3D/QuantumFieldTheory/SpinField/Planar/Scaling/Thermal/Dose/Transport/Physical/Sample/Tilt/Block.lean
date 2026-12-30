module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Side

/-! Translation of the two separated annular halves under a source
confined between them. Equality on any open rectangle of time
displacements suffices to compare the unshifted observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Along (Phase Cost flight)
open scoped InnerProductSpace

local notation "μ" => freeState betaChi
local notation "Ω" => SpinConfiguration 2

variable {δ r : ℝ} {F G R S : ι → Ω → ℂ} {Z W : ι → Ω → ℝ} {U : Ultrafilter ι}

def Between (l : Filter ι) (N : ι → ℕ) (δ : ℝ) (Z : ι → Ω → ℝ) : Prop :=
  ∃ B ≥ (1:ℝ), ∀ᶠ i in l,
    Cost μ 1 (cut (δ/2) (N i)) (lower 1 (cut (δ/2) (N i))) B (Z i) ∧
    Cost μ 1 (-cut (δ/2) (N i)) (upper 1 (-cut (δ/2) (N i))) B (Z i)

def Split (l : Filter ι) (N : ι → ℕ) (δ : ℝ) (F G : ι → Ω → ℂ) : Prop :=
  ∀ᶠ i in l, Phase (upper 1 (cut δ (N i))) (F i) ∧ Phase (lower 1 (-cut δ (N i))) (G i)

def moved (n : ℕ) (F G : Ω → ℂ) (t u : ℝ) (σ : Ω) :=
  F (flight 2 (offset t n) σ) * G (flight 2 (offset u n) σ)

def read (N : ι → ℕ) (Z : ι → Ω → ℝ) (F G : ι → Ω → ℂ) (t u : ℝ) (i : ι) :=
  ∫ σ, (Z i σ:ℂ) * moved (N i) (F i) (G i) t u σ ∂vacuum

theorem Priced.between (h : Priced l N y Q) (hn : Tendsto N l atTop)
    (hy : 0 < y) (hd : 0 < δ) :
    Between l N δ (fun i => (Q i).source) :=
  h.sides hn hy (half_pos hd)

theorem Split.rectangle (h : Split (U : Filter ι) N δ F G)
    (hn : Tendsto N (U : Filter ι) atTop) (hd : 0 < δ) (hz : Between (U : Filter ι) N δ Z) :
    Along.Rectangle (U : Filter ι) (read N Z F G) := by
  obtain ⟨B,hB,hz⟩ := hz
  have hl := Along.rectangle free_at_chi (k := 1) (j := 2) (by decide) (sub_pos.mpr (half_lt_self hd))
    hB (spacing_limit hn) (spacing_pos hn) (gap_limit hn (half_pos hd) hd)
    (Z := Z) (F := F) (G := G) ?_ (offset_limit hn)
  · convert hl using 1
    funext x y i
    exact integral_congr_ae (.of_forall fun _ => (mul_assoc _ _ _).symm)
  filter_upwards [h,hz,cut_pos hn (half_pos hd)] with i hi hs hp
  exact ⟨hp.le,cut_mono (half_lt_self hd).le _,hs.1,hs.2,hi⟩

theorem compare (hn : Tendsto N (U : Filter ι) atTop) (hd : 0 < δ) (hr : 0 < r)
    (hz : Between (U : Filter ι) N δ Z) (hw : Between (U : Filter ι) N (r*δ) W)
    (h : Split (U : Filter ι) N δ F G) (h' : Split (U : Filter ι) N (r*δ) R S)
    {c b : ℝ} (he : ∀ᶠ s in 𝓝 c, ∀ᶠ t in 𝓝 b,
      Tendsto (fun i => read N W R S (r*s) (r*t) i - read N Z F G s t i) (U : Filter ι) (𝓝 0)) :
    ∀ s t, Tendsto (fun i => read N W R S (r*s) (r*t) i - read N Z F G s t i)
      (U : Filter ι) (𝓝 0) :=
  (h.rectangle hn hd hz).compare (h'.rectangle hn (mul_pos hr hd) hw) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
