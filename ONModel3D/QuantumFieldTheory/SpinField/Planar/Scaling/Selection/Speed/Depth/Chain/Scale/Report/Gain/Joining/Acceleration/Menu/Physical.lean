module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Probe

/-! A local normalized menu with exact exterior readings.
Both representations use the same finite marked list. -/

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
local notation "K" => normalizedKernel Q


variable {ι : Type} {l : Filter ι} {M b k : ι → ℕ}

variable (s : Signal A X.F u Δ σ)

def Tests (r : ℝ) (m j n b k : ℕ) (f : Word A m → ℝ) (O : W →L[ℝ] ℝ) : Prop :=
  ∀ a, ∑ w, f w * s.weight r m j n b k (X.F.ends.inner a) w =
    O (wordGraph X.h (X.F.ends.inner a) r m j n (s.vector j n b k))

theorem physical (hs : Size X.F r j n) (hl : s.Leg X.h X.c)
    (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) :
    ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ i in l,
      ∃ Y : Calibration.Gap.Menu A (M i) (M i-M i/2) X.m.Q,
        ‖Y.J‖ ≤ C ∧ (∀ w, ‖Y.probe w‖ ≤ D (k i)) ∧
        ∀ f O, Tests X s r (M i) j n (b i) (k i) f O →
          ∀ x, ∑ w, f w * Y.probe w x = O (Y.J x) := by
  obtain ⟨C,hC,hc⟩ := uniform X s hs hl hm hb hk
  obtain ⟨D,hd⟩ := s.probe_bound X.h r j n
  refine ⟨C,hC,fun a => D a*C,?_⟩
  filter_upwards [hc,hb.eventually hd] with i hi he
  let y := s.reading X.h r (M i) j n (b i) (k i)
  obtain ⟨T,h,ht,hJ⟩ := hi
  refine ⟨y.normalized T h,hJ,fun w => ?_,fun f O hf =>
    y.exact T h f O (s.witness X.h _ _ _ _ _ _ f O hf)⟩
  exact ((y.probe w).opNorm_comp_le T).trans (mul_le_mul (he (M i) (k i) w) ht (norm_nonneg T)
    ((norm_nonneg (y.probe w)).trans (he (M i) (k i) w)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
