module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Stationary

/-! Choose the chart delay, then the block depth and rate.
The stationary report is supplied after these choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

variable {σ ε T : ℝ} {A : Type} [Fintype A]

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem blocks (hβ : X₀.F.period = width β) (hd : (M:ℝ)+4 < d)
    (s : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d) (k : ℕ)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
    (b : Range u (scale X₀.F w).val H δ) (mark : Fin 2 → A → ℝ)
    (hε : 0 < ε) (hT : 0 < T) :
    let Z := X₀.atWidth θ hθ
    let R := Z.replacement hg s k
    let r := (scale X₀.F w).val
    ∃ j i, ∃ C ≥ (1:ℝ), ∃ f : ℕ → ℝ, ∀ᶠ a in atTop,
    ∃ z : Collar X₀.F u r (r*δ/10) a, ∃ P D, ∀ᶠ n in atTop,
      let m := level X₀ β (a+n)
      Cluster.Scheme X₀.F u r H δ m a ∧ BlockDepth X₀ z M m n C P D ∧
      rate (B^(a+n)) D d ∈ Set.Ioo (0:ℝ) (((width m:ℝ)^(M+1))⁻¹) ∧
      i < a+n+w ∧ r/(width m:ℝ) * B^(a+n+w-i) = (scale X₀.F i).val ∧
      ∀ (Y : A → E) (hy : ‖Y‖ ≤ T) (ht : ε ≤ |R.scalar mark R.base Y|),
        Nonempty (Menu.Column X₀ (Menu.fixed R mark hg.positive hε hT Y hy ht) Z.h hw
          r m j i 0 (a+n+w-i) C (f (a+n))) := by
  obtain ⟨j,i,C,hC,f,hf⟩ := Menu.stationary X₀ hβ s hg k hw hθ b.width mark hε hT
  refine ⟨j,i,C,hC,f,?_⟩
  filter_upwards [delays X₀ b] with a z
  obtain ⟨P,D,h⟩ := depths X₀ hd hβ z hC
  refine ⟨z,P,D,?_⟩
  have ht : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n a) tendsto_id
  filter_upwards [schemes X₀ b hβ z,h,ht.eventually hf,eventually_gt_atTop 0]
    with n hn hd' hi hpos
  refine ⟨hn,hd',?_,hi.1,Menu.scaling X₀ hβ (by omega) hi.1.le,hi.2⟩
  rw [hd'.width_eq]
  exact ⟨hd'.budget.rate_pos,hd'.budget.fast⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
