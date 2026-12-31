module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Level

/-! The rate precedes the small parameter. Positivity and
locality apply simultaneously to all actual child words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p


variable {β N e : ℕ} {C : ℝ} {D : ℕ → ℝ} (s : Signal A X.F u Δ σ)

def Ready (r : ℝ) (β e : ℕ) (C θ : ℝ) : Prop :=
  ∀ (j n b : ℕ) (D : ℕ → ℝ) (w : Chosen X s r β j n e b C D)
    (start : ℝ → L → W) (advance : ℝ → W → W),
    HasStrictFDerivAt (Function.uncurry start) (fderiv ℝ (Function.uncurry start) 0) 0 →
    HasStrictFDerivAt (Function.uncurry advance) (fderiv ℝ (Function.uncurry advance) 0) 0 →
    (∀ x, fderiv ℝ (Function.uncurry start) 0 (0,x) = w.Y.J x) →
    (∀ x, fderiv ℝ (Function.uncurry advance) 0 (0,x) =
      Shift.lifted (m := X.m) (level X β e) r e x) →
    start 0 0 = 0 → (∀ᶠ t in 𝓝 (0:ℝ), advance t 0 = 0) →
    ∃ a > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ (v : L) (B : ℕ → W),
      ‖v‖ ≤ a*‖t‖ ∧ (∀ i, ‖B i‖ ≤ a*‖t‖*θ^i) ∧
      B 0 = start t v ∧ (∀ i, B (i+1) = advance t (B i)) ∧
      (∀ x, 1/2 ≤ 1 + w.Y.probe x v) ∧
      (∀ x, |w.Y.probe x v| ≤ D (e-n)*(a*‖t‖))

theorem ready (hd : (N:ℝ)+4 < d) (hβ : X.F.period = width β)
    (r : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ e : ℕ in atTop, ∃ θ ∈ Set.Ioo (0:ℝ) (((width (level X β e):ℝ)^(N+1))⁻¹),
      Ready X s r β e C θ := by
  filter_upwards [positive X hd hβ hC] with e he
  obtain ⟨θ,hθ,ht⟩ := he
  refine ⟨θ,hθ,fun j n b D w start advance hi ha hj hf hz hu => ?_⟩
  have hr : |r| ≤ 1/6 := by rw [abs_of_pos w.size.positive]; exact w.size.small
  obtain ⟨a,h,hh⟩ := ht r hr w.Y.J w.Y.right w.column start advance hi ha hj hf hz hu
  refine ⟨a,h,?_⟩
  filter_upwards [hh (D (e-n))] with t h₀
  obtain ⟨v,B,hv,hB,h₁,h₂,h₃⟩ := h₀
  refine ⟨v,B,hv,hB,h₁,h₂,fun x => h₃ _ (w.probe x),fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (w.Y.probe x).le_of_opNorm_le (w.probe x) v |>.trans
    (mul_le_mul_of_nonneg_left hv ((norm_nonneg (w.Y.probe x)).trans (w.probe x)))

theorem available {ι : Type} {l : Filter ι} {g b : ι → ℕ}
    (hd : (N:ℝ)+4 < d) (hr : 0 < r) (hr' : r ≤ 1/6)
    (hl : s.Leg X.h X.c) (hβ : X.F.period = width β)
    (hg : Tendsto g l atTop) (hb : Tendsto b l atTop) :
    ∃ j n, ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ i in l,
      Nonempty (Chosen X s r β j n (g i) (b i) C D) ∧
      ∃ θ ∈ Set.Ioo (0:ℝ) (((width (level X β (g i)):ℝ)^(N+1))⁻¹), Ready X s r β (g i) C θ := by
  obtain ⟨j,n,hs⟩ := exists_size X.h.fit hr hr'
  obtain ⟨C,hC,D,hh⟩ := choose X s hs hl hβ hg hb
  exact ⟨j,n,C,hC,D,hh.and (hg.eventually (ready X s hd hβ r hC))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
