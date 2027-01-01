module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Channel

/-! Fix the common column budget before the delay and choose the depth
before the finite channel. The width used by the channel is exactly
the width paid for by the Euclidean layer expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open scoped Classical Topology

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η)
    {β M a n m j i ℓ : ℕ} {H δ C P D σ ε T : ℝ}

local notation "r" => Subtype.val (scale X₀.F ℓ)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Period.Magnetic
open Speed.Depth.Chain.Lookup.Symmetry

variable {c e t b₀ C₀ : ℝ}

theorem blocks (hβ : X₀.F.period = width β) (hd : (M:ℝ)+4 < d)
    (sp : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d) (k : ℕ)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss X₀.F θ.val ≤ σ)
    (b : Euclidean.Range u r H δ) (mark : Fin 2 → A → ℝ)
    (ρ : Group3 →* Equiv.Perm A) (he : 0 < e) (hc : e < c)
    (ht : 0 ≤ t) (htu : t < u) (hb : u ≤ b₀) (hC₀ : 0 < C₀) :
    let R := (X₀.atWidth θ hθ).replacement hg sp k
    ∀ tr : Report.Trial (R.scalar mark R.base) c,
      ∃ (T : ℝ) (hT : 1 ≤ T), ∃ j i, ∃ C ≥ (1:ℝ), ∃ f : ℕ → ℝ, ∀ᶠ a in atTop,
      ∃ w : Lag.Collar X₀.F u r (r*δ/10) a, ∃ P D, ∀ᶠ n in atTop,
        let m := level X₀ β (a+n)
        ∃ g : Cluster.Scheme X₀.F u r H δ m a,
          Euclidean.BlockDepth X₀ w M m n C P D ∧
          Acceleration.rate (B^(a+n)) D d ∈ Set.Ioo (0:ℝ) (((width m:ℝ)^(M+1))⁻¹) ∧
          i < a+n+ℓ ∧ r/(width m:ℝ) * B^(a+n+ℓ-i) = (scale X₀.F i).val ∧
          Calibrated X₀ R mark ρ tr hw hθ hg.positive hc (one_pos.trans_le hT)
            t b₀ C₀ g j i n C D (f (a+n)) := by
  intro R tr
  have hu := lt_of_le_of_lt ht htu
  obtain ⟨T,hT,hb₀⟩ := Calibration.Stationary.attracting_ready R θ mark tr he hc
    (Orbit.project_norm (F := X₀.F) (u := u) ρ) X₀.h.fit.one hu X₀.h.upper ht htu hb hC₀
    sp.positive.le hg.positive hs hl
  have hT₀ := one_pos.trans_le hT
  obtain ⟨j,i,C,hC,f,hf⟩ := Euclidean.blocks X₀ hβ hd sp hg k hw.le hθ b mark
    (sub_pos.mpr hc) hT₀
  refine ⟨T,hT,j,i,C,hC,f,?_⟩
  filter_upwards [hf] with a ha
  obtain ⟨w,P,D,hn⟩ := ha
  refine ⟨w,P,D,?_⟩
  obtain ⟨h₁,h₂⟩ := levels X₀ hβ a
  filter_upwards [hn,h₁.eventually hb₀,h₂] with n hn hk hp
  obtain ⟨g,hdepth,hrate,hi,heq,hz⟩ := hn
  refine ⟨g,hdepth,hrate,hi,heq,?_⟩
  intro K hK hE
  obtain ⟨Θ,inst,S,hη,hmark,hr,hclear,hop,hreal,hest⟩ := hk hp K hK hE
  refine ⟨Θ,inst,S,hη,hmark,hr,hclear,hop,hreal,fun htest => ?_⟩
  obtain ⟨U,hU,hy,hv,hat⟩ := hest htest
  exact ⟨U,hU,hat,matched X₀ R mark hw hθ hg.positive (sub_pos.mpr hc) hT₀
    g w hdepth j i (f (a+n)) hz rfl hU hη hop hy hv (Meet.Terminal.rule hK 0)⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
